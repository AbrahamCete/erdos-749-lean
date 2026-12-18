import Erdos749.Deviation

open Finset MeasureTheory Real Filter
open scoped Classical
noncomputable section
namespace Erdos749.Angular

/-!
Tangent estimates are used with a common reference r for all penalty
rows. The positive variance from the moving averages pays for the
variance subtracted by each logarithmic-mean test.
-/

def variation (F : Finset ℕ) (r t : ℝ) := (G F t - r/√t)^2
def variance (F : Finset ℕ) (N K : ℕ) (r : ℝ) :=
  ∫ t in cut N..cut K, variation F r t

lemma var_int (F : Finset ℕ) (N K : ℕ) (r : ℝ) :
    IntervalIntegrable (variation F r) volume (cut N) (cut K) := by
  apply ContinuousOn.intervalIntegrable
  exact ((G_cont F).continuousOn.sub (continuousOn_const.div (by fun_prop)
    (fun _ hx => (sqrt_pos.mpr (band_pos hx)).ne'))).pow 2

lemma variance_nn (F : Finset ℕ) (N K : ℕ) (hK : K ≤ N) (r : ℝ) : 0 ≤ variance F N K r :=
  intervalIntegral.integral_nonneg (cut_anti hK) fun _ _ => sq_nonneg _

def main2 (F : Finset ℕ) (N K : ℕ) := ∫ t in cut N..cut K, G F t ^ 2
def main4 (F : Finset ℕ) (N K : ℕ) := ∫ t in cut N..cut K, t * G F t ^ 4

lemma row_tangent (w : Row) (F : Finset ℕ) (N K : ℕ) (hK : K ≤ N) (r : ℝ) :
    (rowMean w:ℝ)^2 * (main2 F N K - variance F N K r) + 2*(rowMean w:ℝ)*r *
      (∫ t in cut N..cut K, rowDelta w F t) ≤ (pulse w).diagTerm F := by
  let μ : ℝ := rowMean w
  have ha := ((G_cont F).pow 2).intervalIntegrable (μ := volume) (cut N) (cut K)
  have hv := var_int F N K r
  have hd := ((diag_cont w F).pow 2).intervalIntegrable (μ := volume) (cut N) (cut K)
  have ht := (delta_int w F N K).const_mul (2*μ*r)
  have he (t : ℝ) (_h : t ∈ Set.Icc (cut N) (cut K)) :
      μ^2 * (G F t ^ 2 - variation F r t) + 2*μ*r * rowDelta w F t ≤
      (pulse w).diagonal F t ^ 2 := by
    unfold variation rowDelta
    have hs := sq_nonneg ((pulse w).diagonal F t - μ*r/√t)
    simp only [div_eq_mul_inv, μ] at hs ⊢
    linarith only [hs]
  have hh := intervalIntegral.integral_mono_on (cut_anti hK)
    (((ha.sub hv).const_mul (μ^2)).add ht) hd he
  rw [intervalIntegral.integral_add ((ha.sub hv).const_mul (μ^2)) ht,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_sub ha hv,
      intervalIntegral.integral_const_mul] at hh
  change μ^2 * (main2 F N K - variance F N K r) + _ ≤ _ at hh
  refine hh.trans ?_
  rw [intervalIntegral.integral_of_le (cut_anti hK)]
  exact setIntegral_mono_set ((pulse w).diagonal_int F)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall fun _ h => (cut_pos N).trans h.1)

def fineCoeff (d : Data) (r : ℝ) :=
  agg d.diag fun w => |2*(rowMean w:ℝ)*r| * rowBudget w

lemma fineCoeff_nn (d : Data) (r : ℝ) : 0 ≤ fineCoeff d r :=
  agg_nonneg _ _ fun _ => mul_nonneg (abs_nonneg _) (rowBudget_nn _)

lemma fine_tangent {F : Finset ℕ} {N : ℕ} (hF : F ⊆ range N) {η : ℝ} (he : 0 < η)
    {K : ℕ} (hK : K ≤ N) (d : Data) (r : ℝ) :
    (d.weight:ℝ) * (main2 F N K - variance F N K r) ≤
      fine d F + fineCoeff d r * boundaryLoss F N η := by
  rw [weight_eq,fineCoeff,fine,← agg_mul,← agg_mul,← agg_add]
  refine agg_mono _ fun w => ?_
  have h := mul_le_mul_of_nonneg_left (delta_bound w hF he K) (abs_nonneg (2*(rowMean w:ℝ)*r))
  rw [← abs_mul] at h
  linarith only [(abs_le.mp h).1, row_tangent w F N K hK r]

lemma fourth_at {a b r X t : ℝ} (_ha : 0 < a) (hr : 0 ≤ r) (he : a * r^2 = b)
    (hX : 0 ≤ X) (ht : 0 < t) :
    2*a*b*X^2 + a*b*(X-r/√t)^2 ≤ a^2*(t*X^4) + b^2 * t⁻¹ := by
  have hl := mul_nonneg (sq_nonneg (√t*X-r))
    (show 0 ≤ (√t*X+r)^2-r^2 by nlinarith [mul_nonneg (sqrt_nonneg t) hX])
  apply le_of_mul_le_mul_left _ ht
  have hx : t * (X-r/√t)^2 = (√t*X-r)^2 := by
    nth_rw 1 [← sq_sqrt ht.le]
    rw [← mul_pow]
    have hh := sqrt_pos.2 ht
    field_simp
  subst b
  rw [mul_add,mul_add,mul_left_comm t (a*(a*r^2)),hx]
  have hi := mul_nonneg (sq_nonneg a) hl
  have hm := mul_inv_cancel₀ ht.ne'
  have hu : √t ^ 4 = t^2 := by rw [show 4=2*2 by rfl, pow_mul,sq_sqrt ht.le]
  linarith only [hi, congrArg (fun z => a^2 * X^4 * z) hu,
    congrArg (fun z => a^2*r^2*X^2*z) (sq_sqrt ht.le),congrArg (fun z => a^2*r^4*z) hm]

lemma fourth_tangent {a b r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (he : a*r^2 = b)
    (F : Finset ℕ) (N K : ℕ) (hK : K ≤ N) :
    2*a*b * main2 F N K + a*b * variance F N K r ≤ a^2 * main4 F N K + b^2 * width K N := by
  have hi := (((G_cont F).pow 2).intervalIntegrable (μ := volume) (cut N) (cut K)).const_mul (2*a*b)
  have hv := (var_int F N K r).const_mul (a*b)
  have ht : IntervalIntegrable (fun t => t * G F t ^ 4) volume (cut N) (cut K) :=
    (continuous_id.mul ((G_cont F).pow _)).intervalIntegrable _ _
  have hx := intervalIntegral.integral_mono_on (cut_anti hK) (hi.add hv)
    ((ht.const_mul (a^2)).add ((width_int N K).const_mul (b^2)))
    (fun t h => fourth_at ha hr he (G_nn F t) ((cut_pos _).trans_le h.1))
  rw [intervalIntegral.integral_add hi hv,intervalIntegral.integral_add
    (ht.const_mul (a^2)) ((width_int N K).const_mul (b^2))] at hx
  simpa only [intervalIntegral.integral_const_mul,width_integral,Pi.pow_apply,main2,variance,main4] using hx

end Erdos749.Angular
