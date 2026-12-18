import Erdos749.MixedCover

open Finset Real Erdos749.Packets Erdos749.Janson
open scoped Classical
noncomputable section
namespace Erdos749.Mixed

/-!
A high self count contains many disjoint two-element witnesses: at most
one pair lies on the diagonal, and distinct unordered pairs with fixed
sum are disjoint. The upper tail follows by counting the smaller entries.
-/

variable {M k s q b : ℕ} {F : Finset ℕ}

def small (n : ℕ) (D : Finset ℕ) :=
  D.filter fun x => x < n-x ∧ n-x ∈ D

def ends (n : ℕ) (T : Finset ℕ) :=
  T ∪ T.image (n-·)

lemma self_le (F : Finset ℕ) (n : ℕ) :
    ways F F n ≤ 2*(small n F).card+1 := by
  let L := small n F
  have he : ways F F n ≤ (insert (n/2) (ends n L)).card := by
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro p hp
      obtain ⟨⟨hx,hy⟩,h⟩ := mem_solutions.mp hp
      rcases lt_trichotomy p.1 p.2 with hl | he | hg
      · apply mem_insert_of_mem
        apply mem_union_left
        apply mem_filter.mpr
        exact ⟨hx,by omega,by rwa [show n-p.1 = p.2 by omega]⟩
      · exact mem_insert.mpr (.inl (by omega))
      · apply mem_insert_of_mem
        apply mem_union_right
        exact mem_image.mpr ⟨p.2,
          mem_filter.mpr ⟨hy,by omega,by rwa [show n-p.2 = p.1 by omega]⟩,by omega⟩
    · intro p hp t ht h
      have := (mem_solutions.mp hp).2
      have := (mem_solutions.mp ht).2
      exact Prod.ext h (by omega)
  refine he.trans ((card_insert_le _ _).trans (Nat.add_le_add_right ?_ _))
  refine (card_union_le _ _).trans ?_
  rw [two_mul]
  exact Nat.add_le_add_left card_image_le _

lemma ends_card {n : ℕ} (ht : ∀ x ∈ F, x < n-x) : (ends n F).card = 2*F.card := by
  have hd : Disjoint F (F.image (n-·)) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
    have := ht _ hx
    have := ht _ hy'
    omega
  have hi : Set.InjOn (n-·) F := by
    intro x hx y hy h
    have := ht _ hx
    have := ht _ hy
    dsimp at h
    omega
  rw [ends,card_union_of_disjoint hd,card_image_of_injOn hi,two_mul]

def locations (M b : ℕ) :=
  ((range (4*M)) ×ˢ ((range (2*M)).powersetCard b)).filter fun z =>
    ∀ x ∈ z.2, x < z.1-x

lemma locations_card (M b : ℕ) : (locations M b).card ≤ 4*M*(2*M)^b := by
  refine (card_filter_le _ _).trans ?_
  rw [card_product,card_powersetCard,card_range,card_range]
  exact Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)

lemma extracted {n : ℕ} (h : 2*b < ways F F n) (hr : F ⊆ range (2*M)) :
    ∃ z ∈ locations M b, ends z.1 z.2 ⊆ F := by
  have hn : n < 4*M := by
    obtain ⟨p,hp⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt h : 0 < (solutions F F n).card)
    obtain ⟨⟨hx,hy⟩,he⟩ := mem_solutions.mp hp
    have := mem_range.mp (hr hx)
    have := mem_range.mp (hr hy)
    omega
  have hb : b ≤ (small n F).card := by have := self_le F n; omega
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq hb
  have hs : T ⊆ F := ht.trans (filter_subset _ _)
  refine ⟨(n,T),mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hn,
    mem_powersetCard.mpr ⟨hs.trans hr,hc⟩⟩,fun x hx => (mem_filter.mp (ht hx)).2.1⟩,?_⟩
  apply union_subset hs
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp (ht hy)).2.2

def heavy (b : ℕ) (D : Finset ℕ) := ∃ n, 2*b < ways D D n

theorem self_failure [NeZero q] :
    (univ.expect fun w : Mask (Space k M) q => flag (heavy b (history w))) ≤
      4*M*(2*(M:ℝ))^b*((k:ℝ)/q)^(2*b) := by
  let f (w : Mask (Space k M) q) (z : ℕ × Finset ℕ) :=
    flag (ends z.1 z.2 ⊆ history w)
  have he (w : Mask (Space k M) q) :
      flag (heavy b (history w)) ≤ ∑ z ∈ locations M b, f w z := by
    apply union_flag (fun _ _ => flag_nn _)
    rintro ⟨n,h⟩
    obtain ⟨z,hz,hf⟩ := extracted h (history_range w)
    exact ⟨z,hz,(flag_one hf).ge⟩
  have hf (z) (hz : z ∈ locations M b) :
      (univ.expect fun w : Mask (Space k M) q => f w z) ≤ ((k:ℝ)/q)^(2*b) := by
    obtain ⟨hu,hl⟩ := mem_filter.mp hz
    obtain ⟨_,hc⟩ := mem_powersetCard.mp (mem_product.mp hu).2
    simpa [ends_card hl,hc,f] using cover_mean (q := q) (M := M) (k := k) (ends z.1 z.2)
  refine (expect_le_expect fun w _ => he w).trans ?_
  rw [expect_sum_comm]
  refine (sum_le_sum hf).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast locations_card M b) (by positivity)

end Erdos749.Mixed
