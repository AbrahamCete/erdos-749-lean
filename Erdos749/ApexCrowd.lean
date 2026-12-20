import Erdos749.ApexEdges

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Apex

variable {d s C z m n i j a b k t : ℕ} {D X Y T U W A B F G : V}

/-! A marker is added in pairs. A shift may belong to both new
translates of the core. It becomes hot only on its third visit, so
new hot shifts were already present before that pair was added. -/

def plus (W Y : V) := image₂ (· + ·) Y W
def overlap (W Y : V) (a : ℕ) := (plus W Y).filter fun m => ∃ j ∈ W, a+j=m
def poor (W Y : V) (z : ℕ) := (image₂ (· - ·) (plus W Y) W).filter fun a =>
  z^6 < (overlap W Y a).card

def hot (W Y : V) := (plus W Y).filter fun m => 3 ≤ (trail Y W m).card

lemma not_poor (ha : a ∉ poor W Y z) : (overlap W Y a).card ≤ z^6 := by
  by_contra! h
  obtain ⟨m,hm⟩ := card_pos.mp (lt_of_le_of_lt (by omega : 0 ≤ z^6) h)
  obtain ⟨hm,j,hj,he⟩ := mem_filter.mp hm
  exact ha (mem_filter.mpr ⟨mem_image₂.mpr ⟨m,hm,j,hj,by omega⟩,h⟩)

lemma not_hot (hm : m ∉ hot W Y) : (trail Y W m).card ≤ 2 := by
  by_contra! he
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < (trail Y W m).card)
  obtain ⟨hi,j,hj,h⟩ := mem_trail.mp hi
  exact hm (mem_filter.mpr ⟨mem_image₂.mpr ⟨i,hi,j,hj,h⟩, he⟩)

lemma poor_size (W Y z) :
    (poor W Y z).card * z^6 ≤ Y.card * W.card * W.card := by
  let P := poor W Y z
  let B := plus W Y
  have hh : P.card * z^6 ≤ ∑ a ∈ P, (overlap W Y a).card :=
    (card_nsmul_le_sum P _ _ (fun a ha => (mem_filter.mp ha).2.le) :
      P.card • z^6 ≤ _)
  let f (x : Σ _ : ℕ, ℕ) := (x.2, x.2-x.1)
  have he : (P.sigma (overlap W Y)).card ≤ (B ×ˢ W).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · rintro ⟨a,m⟩ ha
      obtain ⟨h,j,hj,he⟩ := mem_filter.mp (mem_sigma.mp ha).2
      change a+j=m at he
      exact mem_product.mpr ⟨h,by change m-a ∈ W; rwa [show m-a=j by omega]⟩
    rintro ⟨a,m⟩ ha ⟨b,n⟩ hb he
    obtain ⟨_,j,_,hj⟩ := mem_filter.mp (mem_sigma.mp ha).2
    obtain ⟨_,k,_,hk⟩ := mem_filter.mp (mem_sigma.mp hb).2
    change a+j=m at hj
    change b+k=n at hk
    simp only [f,Prod.mk.injEq] at he
    simp only [Sigma.mk.injEq]
    obtain ⟨rfl,rfl⟩ : a=b ∧ m=n := by omega
    simp
  rw [card_sigma, card_product] at he
  exact hh.trans (he.trans (Nat.mul_le_mul_right _ (card_image₂_le _ _ _)))

lemma trail_step (a b Y W m) :
    (trail (insert a (insert b Y)) W m).card ≤ (trail Y W m).card + 2 := by
  have he : trail (insert a (insert b Y)) W m ⊆ insert a (insert b (trail Y W m)) := by
    intro i hi
    simp only [mem_trail,mem_insert] at *
    grind
  exact (card_le_card he).trans (by
    have := card_insert_le a (insert b (trail Y W m))
    have := card_insert_le b (trail Y W m)
    omega)

lemma hot_step (ha : a ∉ poor W Y z) (hb : b ∉ poor W Y z)
    (hu : (hot W Y).card ≤ Y.card*z^6) (he : a ∉ Y) (hf : b ∉ Y) (hne : a ≠ b) :
    (hot W (insert a (insert b Y))).card ≤ (insert a (insert b Y)).card*z^6 := by
  have hh : hot W (insert a (insert b Y)) ⊆ hot W Y ∪
      (overlap W Y a ∪ overlap W Y b) := by
    intro m hm
    have hc := (mem_filter.mp hm).2
    have hg := trail_step a b Y W m
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < (trail Y W m).card)
    obtain ⟨hi,j,hj,h⟩ := mem_trail.mp hi
    have hp : m ∈ plus W Y := mem_image₂.mpr ⟨i,hi,j,hj,h⟩
    by_cases h₁ : ∃ w ∈ W, a+w=m
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hp,h₁⟩))
    by_cases h₂ : ∃ w ∈ W, b+w=m
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hp,h₂⟩))
    have ht : trail (insert a (insert b Y)) W m ⊆ trail Y W m := by
      intro x hx
      simp only [mem_insert,mem_trail] at *
      grind
    exact mem_union_left _ (mem_filter.mpr ⟨hp,hc.trans (card_le_card ht)⟩)
  have hl := (card_le_card hh).trans (card_union_le _ _)
  have hv := card_union_le (overlap W Y a) (overlap W Y b)
  rw [card_insert_of_notMem (show a ∉ insert b Y by simp [he,hne]),card_insert_of_notMem hf,
    add_mul,one_mul,add_mul,one_mul]
  have := not_poor ha
  have := not_poor hb
  omega

end Erdos749.Moment.Apex
