import Erdos749.BasinMount

/-! No day is skipped. The induction carries a separate guarantee
on the end of the current row. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Basin
open Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}
variable {R C J : ℕ}

variable {Z : Finset ℕ}

lemma mount (o : Opening e s P K m k) (v : Window e s) (h : Ready e c C)
    (hy : Base Y s e)
    (hx : ∀ x ∈ X, first s ≤ x)
    (hc : ∀ t, Costs (PairAt X X t) (selfCost C e))
    (hm : ∀ t < 2*endAt s e, Costs (PairAt X Y t) (cross m c e))
    (ht : ∀ t < 2*endAt s e, clearAt s e ≤ t → Costs (PairAt X Y t) (tailCost e))
    (hl : ∀ Z : Finset ℕ, X ∩ range (endAt s e) ⊆ Z → lit (↑Z) s e) :
    ∃ Z, Stage Y Z s e c := by
  let Z := Y ∪ (X ∩ range (endAt s e))
  have hz : Z ⊆ Y ∪ X := union_subset_union Subset.rfl inter_subset_left
  have he (z : ℕ) (hz' : z ∈ Z) : z < endAt s e := by
    rcases mem_union.mp hz' with h|h
    · exact (hy.ends z h).trans_le (Nat.pow_le_pow_right (by decide)
        (show s ≤ s+Inlet.span e by omega))
    · exact mem_range.mp (mem_inter.mp h).2
  have hj (t : ℕ) (h' : first s ≤ t) :
      mild e * sumRep (↑Z) t ≤ chargeFactor c * scale e := by
    by_cases hw : 2*endAt s e ≤ t
    · rw [offload he hw,mul_zero]
      exact Nat.zero_le _
    exact (Nat.mul_le_mul_left _ (price_union hz (hy.tail _ h') (hc t)
      (hm t (by omega)))).trans (h.early_cost o v)
  refine ⟨Z,subset_union_left,?_,he,?_,hj,?_,hl Z subset_union_right⟩
  · intro z hz' h'
    rcases mem_union.mp hz' with h|h
    · exact False.elim (h' h)
    · exact hx _ (mem_inter.mp h).1
  · intro t
    rcases lt_or_ge t (first s) with h'|h'
    · refine (prefix_le ?_).trans (hy.global _)
      intro x hx' hxZ
      rcases mem_union.mp (hz hxZ) with h|h
      · exact h
      · have := hx _ h
        omega
    · exact Nat.le_of_mul_le_mul_left ((hj _ h').trans
        (Nat.mul_le_mul_right _ h.mild_big)) (mild_pos v.start)
  · intro t h'
    by_cases hw : 2*endAt s e ≤ t
    · rw [offload he hw]
      exact Nat.zero_le _
    have hh := price_union hz (offload hy.ends ((starts_late v).trans h')).le
      (hc t) (ht t (by omega) h')
    rw [zero_add] at hh
    exact hh.trans h.strong_cost

end Erdos749.Basin
