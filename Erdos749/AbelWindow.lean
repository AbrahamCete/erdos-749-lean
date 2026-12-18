import Erdos749.AbelMass

open Finset MeasureTheory Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology
noncomputable section
namespace Erdos749.Abel

/-!
Integration over an Abel arc costs at most three units beyond the
harmonic mass of its multiplicative window, uniformly in both endpoints.
-/

variable {K N : ℕ}

lemma log_int_arc (K N : ℕ) :
    IntervalIntegrable (fun q => (1-q)⁻¹) volume (mark K) (mark N) := by
  apply ContinuousOn.intervalIntegrable
  refine ContinuousOn.inv₀ (by fun_prop) fun q h => (sub_pos.mpr ?_).ne'
  exact h.2.trans_lt (max_lt (mark_lt K) (mark_lt N))

lemma log_arc (K N : ℕ) :
    (∫ q in mark K..mark N, (1-q)⁻¹) = Angular.width K N := by
  rw [intervalIntegral.integral_comp_sub_left (fun q => q⁻¹) 1]
  simp only [mark,sub_sub_cancel,Angular.width_integral]

lemma power_bound (n : ℕ) (K N : ℕ) :
    (∫ q in mark K..mark N, q^n) ≤ 1 / pt n := by
  rw [integral_pow,pt]
  exact div_le_div_of_nonneg_right
    ((sub_le_self _ (pow_nonneg (mark_nn _) _)).trans (pow_le_one₀ (mark_nn _) (mark_lt _).le))
    (by positivity)

lemma mid_cont (S : Set ℕ) (K N : ℕ) : Continuous (mid S K N) := by
  unfold mid
  fun_prop

lemma majorant_cont (S : Set ℕ) (K N : ℕ) : Continuous (majorant S K N) := by
  have := mid_cont S K N
  unfold majorant
  fun_prop

lemma mid_bound (S : Set ℕ) (K N : ℕ) :
    (∫ q in mark K..mark N, mid S K N q) ≤ window S K N + 1 := by
  have hu : ∑ i ∈ Ico K N, (1 / pt i - 1 / den i) ≤ 1 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg
      (show Ico K N ⊆ range N from fun _ hs => mem_range.mpr (mem_Ico.mp hs).2) ?_) ?_
    · intro i _ _
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (pt_pos i) (by unfold den pt; linarith))
    · have ht := sum_range_sub' (fun i => 1 / pt i) N
      simp only [pt_succ, show pt 0 = 1 by simp [pt]] at ht
      linarith only [ht,one_div_pos.mpr (pt_pos N)]
  unfold mid
  rw [intervalIntegral.integral_finsetSum (f := fun i q => hit S i * q^i)
    (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  apply le_trans _ (add_le_add_right hu _)
  rw [window,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [intervalIntegral.integral_const_mul]
  by_cases h : i ∈ S
  · rw [hit,ite_eq_left h,one_mul]
    linarith only [power_bound i K N]
  · rw [hit,ite_eq_right h,zero_mul,zero_div,zero_add]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (pt_pos i) (by unfold den pt; linarith))

lemma majorant_integral (S : Set ℕ) (K N : ℕ) :
    (∫ q in mark K..mark N, majorant S K N q) ≤ window S K N + 3 := by
  have h₁ := (mid_cont S K N).intervalIntegrable (μ := volume) (mark K) (mark N)
  have h₂ : IntervalIntegrable (fun q => pt N * q^N) volume (mark K) (mark N) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h₃ : IntervalIntegrable (fun _ => (K:ℝ)) volume (mark K) (mark N) :=
    intervalIntegrable_const
  have ht : (mark N - mark K) * (K:ℝ) ≤ 1 := by
    have hh : mark N - mark K ≤ 1 / pt K := by
      unfold mark cut
      linarith only [one_div_pos.mpr (pt_pos N)]
    apply (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)).trans
    unfold pt
    field_simp
    linarith
  have hv : pt N * (∫ q in mark K..mark N, q^N) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (power_bound N K N) (pt_pos _).le).trans_eq
      (by rw [mul_one_div,div_self (pt_pos _).ne'])
  unfold majorant
  rw [intervalIntegral.integral_add (h₃.add h₁) h₂,intervalIntegral.integral_add h₃ h₁,
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul]
  linarith only [mid_bound S K N,ht,hv]

end Erdos749.Abel
