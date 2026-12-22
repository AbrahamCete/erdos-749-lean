import Erdos749.JuniperSlope

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Juniper
open Cedar

variable {a b c d e f g h i j k l m n p q r s t u v w x y z R H L N M : ℕ}

/-! A positive sum-product operation. Every occurrence has the same
shape in every characteristic; this will matter when lifting a box. -/

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def pair {α : Type} [Add α] [DecidableEq α] (T : Finset α) := T + T
def sun {α : Type} [Add α] [Mul α] [DecidableEq α] (T : Finset α) :=
  pair (pair (pair (T*T)))

lemma sun_mono {α : Type} [Add α] [Mul α] [DecidableEq α] {S T : Finset α}
    (ht : T ⊆ S) : sun T ⊆ sun S := by
  have hh := mul_subset_mul ht ht
  have hl := add_subset_add hh hh
  have hu := add_subset_add hl hl
  exact add_subset_add hu hu

lemma majority {S : Finset F} (h : Fintype.card F < 2*S.card) (z : F) :
    z ∈ pair S := by
  let T := S.image (z-·)
  have he : T.card = S.card := card_image_of_injective S (by
    intro x y he; exact sub_right_inj.mp he)
  obtain ⟨x,hx⟩ := inter_nonempty_of_card_lt_card_add_card
    (subset_univ S) (subset_univ T) (by rw [card_univ,he,← two_mul]; exact h)
  obtain ⟨hl,hr⟩ := mem_inter.mp hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hr
  exact mem_add.mpr ⟨_,hl,_,hy,sub_add_cancel ..⟩

omit [Fintype F] in
lemma positive_ray {A : Finset F} {r a b c d : F}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hr : a+b+r*(c+d)=0) {z : F} (hz : z ∈ shade A (-r)) :
    (c+d)*z ∈ pair (pair (A*A)) := by
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hz
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  unfold ray
  simp only
  exact mem_add.mpr ⟨_,mem_add.mpr ⟨_,mul_mem_mul hc hx,_,mul_mem_mul hd hx,rfl⟩,
    _,mem_add.mpr ⟨_,mul_mem_mul ha hy,_,mul_mem_mul hb hy,rfl⟩,by linear_combination y * hr⟩

theorem gather {A : Finset F} (ha : Fintype.card F < A.card^2)
    (he : ∀ a ∈ A, ∀ b ∈ A, a+b ≠ 0) : sun A = univ := by
  obtain ⟨r,hp,hm⟩ := wide A ha
  obtain ⟨x,hx,y,hy,hs⟩ := mem_add.mp (majority hp 0)
  obtain ⟨⟨a,c⟩,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨⟨b,d⟩,hb,rfl⟩ := mem_image.mp hy
  obtain ⟨ha,hc⟩ := mem_product.mp ha
  obtain ⟨hb,hd⟩ := mem_product.mp hb
  have hr : a+b+r*(c+d)=0 := by
    simp only [ray] at hs
    linear_combination hs
  have hu := he _ hc _ hd
  refine eq_univ_iff_forall.mpr fun z => ?_
  obtain ⟨x,hx,y,hy,hs⟩ := mem_add.mp (majority hm (z/(c+d)))
  exact mem_add.mpr ⟨_,positive_ray ha hb hc hd hr hx,_,positive_ray ha hb hc hd hr hy,
    by rw [← mul_add,hs,mul_div_cancel₀ _ hu]⟩

variable [Fact p.Prime] {A : Finset (ZMod p)}

lemma half (hp : 2 < p) (A : Finset (ZMod p)) :
    ∃ B ⊆ A, A.card ≤ 2*B.card+1 ∧ ∀ a ∈ B, ∀ b ∈ B, a+b ≠ 0 := by
  let S := A.erase 0
  let P (x : ZMod p) := x.val < (-x).val
  have step (x : ZMod p) (hx : x ∈ S) : P (-x) ↔ ¬ P x := by
    have hh : x ≠ 0 := (mem_erase.mp hx).1
    have he : x.val ≠ (-x).val := by
      intro hw
      have hj := (ZMod.val_injective p) hw
      have hr : (2:ZMod p) ≠ 0 := by
        exact_mod_cast (show ((2:ℕ) : ZMod p) ≠ 0 from fun e =>
          Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hp ((ZMod.natCast_eq_zero_iff ..).mp e))
      apply hh
      have hz : (2:ZMod p)*x = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp hj
      exact (mul_eq_zero.mp hz).resolve_left hr
    unfold P
    rw [neg_neg]
    omega
  have he : A.card ≤ S.card+1 := by unfold S;rw [card_erase_eq_ite];split <;> omega
  have hv := card_filter_add_card_filter_not (s:=S) P
  by_cases hb : A.card ≤ 2*(S.filter P).card+1
  · refine ⟨_,(filter_subset P S).trans (erase_subset ..),hb,?_⟩
    intro x hx y hy hxy
    rw [eq_neg_of_add_eq_zero_right hxy] at hy
    exact (step _ (mem_filter.mp hx).1).mp (mem_filter.mp hy).2 (mem_filter.mp hx).2
  · refine ⟨_,(filter_subset (fun x => ¬P x) S).trans (erase_subset ..),by omega,?_⟩
    intro x hx y hy hxy
    rw [eq_neg_of_add_eq_zero_right hxy] at hy
    exact (mem_filter.mp hy).2 ((step _ (mem_filter.mp hx).1).mpr (mem_filter.mp hx).2)

theorem bright (ha : 16*p < A.card^2) : sun A = univ := by
  have he := (card_le_univ A).trans_eq (ZMod.card _)
  have hp : 2 < p := by nlinarith
  obtain ⟨B,hb,hc,hd⟩ := half hp A
  have hh : Fintype.card (ZMod p) < B.card^2 := by
    rw [ZMod.card]
    have hu : A.card ≤ 4*B.card := by
      by_cases hw : B.card = 0
      · have : A.card ≤ 1 := by omega
        nlinarith
      omega
    nlinarith [Nat.pow_le_pow_left hu 2]
  apply Subset.antisymm (subset_univ _)
  rw [← gather hh hd]
  exact sun_mono hb

end Erdos749.Juniper
