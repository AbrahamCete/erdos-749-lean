import Erdos749.CubicTransfer
import Erdos749.CubicExclude

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Cubic

/-! The exact thresholds through order five for actual vanishing
product draws on the vertices, not only their Poisson limits. -/

lemma five_straddle {L : (Fin 5 → ℝ) →L[ℝ] ℝ} (hL : L ≠ 0) :
    ∃ n < 8, L (row 5 (10/3) n) < 0 := by
  by_contra! h
  let B := Pi.basisFun ℝ (Fin 5)
  have expand (x : Fin 5 → ℝ) : ∑ i, x i * L (B i) = L x := by
    simpa [B,map_sum,Pi.basisFun_repr,smul_eq_mul] using congrArg L (B.sum_repr x)
  have h' (n : ℕ) (hn : n < 8) :
      0 ≤ ∑ i, row 5 (10/3) n i * L (B i) := by rw [expand]; exact h n hn
  have a := h' 0 (by decide)
  have b := h' 1 (by decide)
  have c := h' 3 (by decide)
  have e := h' 4 (by decide)
  have f := h' 6 (by decide)
  have g := h' 7 (by decide)
  norm_num [Fin.sum_univ_succ,row,sample,fall,Nat.descFactorial] at a b c e f g
  have hz (i : Fin 5) : L (B i) = 0 := by
    fin_cases i <;> norm_num <;> linarith only [a,b,c,e,f,g]
  apply hL
  ext x
  simpa [hz] using (expand x).symm

theorem seventeen : Possible 5 8 := by
  apply interior_transfer (u := 10/3) (by decide) (by norm_num)
  apply full_hull
  · exact (nonempty_range_iff.mpr (by decide : 8 ≠ 0)).image _
  · intro L hl
    obtain ⟨i,hi,he⟩ := five_straddle hl
    exact ⟨_,mem_image_of_mem _ (mem_range.mpr hi),he⟩

theorem low {t g : ℕ} (ht : 2 ≤ t) (hu : t ≤ 3) : Possible t g ↔ 4 ≤ g := by
  refine ⟨fun h => ?_,fun hg => nine_possible.relax hu hg⟩
  by_contra hg
  exact not_three (h.relax ht (by omega))

theorem high {t g : ℕ} (ht : 4 ≤ t) (hu : t ≤ 5) : Possible t g ↔ 8 ≤ g := by
  refine ⟨fun h => ?_,fun hg => seventeen.relax hu hg⟩
  by_contra hg
  exact not_seven (h.relax ht (by omega))

end Erdos749.Moment.Cubic
