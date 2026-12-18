import Erdos749.UpperGap
import Erdos749.Threshold

open Finset MeasureTheory Real Filter AdditiveCombinatorics
open scoped Pointwise Classical
noncomputable section
namespace Erdos749

/-!
Upper natural density one forces infinitely many eightfold sums.
Under a fixed cap and lower natural density one, those sums themselves
have a positive lower natural density, uniformly in the set.
-/

lemma heavy_bound {A : Set ℕ} {C : ℝ} (hC : 8 ≤ C)
    (h : ∀ᶠ n in atTop, (sumRep A n:ℝ) ≤ C) :
    ∃ B : ℝ, ∀ N, heavyCost A N ≤ (C-2)*(C-6) * preCount (high A 8) N + B := by
  obtain ⟨B,hB⟩ := eventual_sum_le (h.mono fun _ hs => penalty_at hC hs)
  refine ⟨B,fun N => ?_⟩
  rw [← sum_hit,Finset.mul_sum]
  exact hB N

theorem lower_high_density :
    ∃ δ > (0:ℝ), ∀ (A : Set ℕ) {C : ℝ}, 8 ≤ C → (∀ᶠ n in atTop, (sumRep A n:ℝ) ≤ C) →
      δ - (1 - (A+A).lowerDensity) ≤ (C-2)*(C-6) * (high A 8).lowerDensity := by
  obtain ⟨δ,hd,h⟩ := prefix_dichotomy
  refine ⟨δ,hd,?_⟩
  intro A C hC ha
  obtain ⟨B,hB⟩ := heavy_bound hC ha
  have hc : 0 < (C-2)*(C-6) := mul_pos (by linarith) (by linarith)
  rw [← div_le_iff₀' hc]
  by_contra! h'
  obtain ⟨p,hp',hp⟩ := exists_between h'
  apply hp'.not_ge
  let η := (δ - (1 - (A+A).lowerDensity) - (C-2)*(C-6)*p)/2
  have he : 0 < η := half_pos (sub_pos.mpr ((lt_div_iff₀' hc).mp hp))
  apply lower_from_partial
  filter_upwards [h,eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually_gt_atTop
    (B/η),density_margin (sub_lt_self (A+A).lowerDensity he)] with N hn hn' ht hh
  have hw : δ * N ≤ prefixCost A N := hn A
  unfold prefixCost at hw
  rw [partial_eq,le_div_iff₀ (by positivity : 0 < (N:ℝ))]
  apply le_of_mul_le_mul_left _ hc
  have hm := (div_lt_iff₀ he).mp ht
  unfold η at hm hh
  linarith only [hm,hh,hw,hB N,count_complement (A+A) N]

theorem near_full_positive_tail :
    ∃ ε > (0:ℝ), ∀ A : Set ℕ, 1-ε ≤ (A+A).lowerDensity →
      ((Nat.cast (R := ℝ) ∘ sumRep A) ≪ (fun _ => (1:ℝ))) → 0 < (high A 8).lowerDensity := by
  obtain ⟨δ,hd,h⟩ := lower_high_density
  refine ⟨δ/2,half_pos hd,?_⟩
  intro A ha hc
  obtain ⟨C,hC⟩ := cap_of_bigO hc
  let D := max 8 C
  have hD : 8 ≤ D := le_max_left _ _
  have hx := h A hD (Eventually.of_forall fun n => (hC n).trans (le_max_right _ _))
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by linarith only [ha,hd]) hx)
    (mul_nonneg (by linarith) (by linarith))

end Erdos749
