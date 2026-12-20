import Erdos749.OrchardInterpolation

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

open scoped Pointwise
open Submodule Module
variable {K ι X : Type} [Field K] [Fintype ι]

def flat (z : ι → X → K) : Submodule K (X → K) := 1 ⊔ linear z

def toll (D : ℕ) := (D + 2) * (D + 1) ^ (D + 1)

/-- The bad slopes are uniform over *all* affine perturbations and all restrictions
to subsets. Neither the underlying set nor the coefficient field has to be finite. -/
theorem quadratic (z H : ι → X → K) (hH : ∀ i, H i ∈ linear z ^ 2)
    {D : ℕ} (hD : Fintype.card ι ≤ D) :
    ∃ B : Finset K, B.card ≤ toll D ∧ ∀ a ∉ B, ∀ {Y : Type} [Fintype Y] (u : Y → X),
      (∀ y y' : Y, (∀ i, z i (u y) = z i (u y')) → y = y') →
      (∀ i, z i ^ 2 + a • H i ∈ along u (flat z)) →
      Fintype.card Y ≤ 2 ^ Fintype.card ι := by
  choose B hc hB using word_pencil z H hH
  refine ⟨(range (D + 2)).biUnion B, ?_, ?_⟩
  · apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _ ∈ range (D + 2), (D + 1) ^ (D + 1) := by
        apply sum_le_sum
        intro k hk
        exact (hc k).trans ((Nat.pow_le_pow_left (hD.trans (Nat.le_succ D)) k).trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_of_lt_succ (mem_range.mp hk))))
      _ = _ := by simp [toll]
  intro a ha Y _ u hsep hsol
  apply interpolate z u hsep
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have ha' : a ∉ B k := fun h =>
      ha (mem_biUnion.mpr ⟨k, mem_range.mpr (by omega), h⟩)
    apply hB k a ha' _ (le_along _ _)
    intro hk' i m hm
    obtain ⟨g, hg, he⟩ := along_iff.mp (hsol i)
    apply along_congr (f := g * m) (fun y => by rw [Pi.mul_apply, he, Pi.mul_apply])
    have h : flat z * linear z ^ (k - 2) ≤ along u (thin z) := by
      rw [flat, Submodule.sup_mul, one_mul, ← pow_succ']
      exact sup_le (ih _ (by omega) (by omega)) (ih _ (by omega) (by omega))
    exact h (mul_mem_mul hg hm)

end Erdos749.Orchard
