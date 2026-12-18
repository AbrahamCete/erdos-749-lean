import Erdos749.Window

open Finset MeasureTheory Real Filter
open scoped Classical
noncomputable section
namespace Erdos749.Angular

/-!
Scale-free error estimates at the moving lower endpoint. Young's inequality
trades an arbitrarily small multiple of the energy for a fixed constant.
-/

variable {F : Finset ℕ} {N K : ℕ} {η : ℝ}

lemma scale_sq (M : ℕ) {t : ℝ} (ht : 0 < t) :
    (∑ s ∈ range M, den s * (t * exp (-(den s*(t/2))))^2) ≤ 4 := by
  let z := t/2
  have hz : 0 < z := half_pos ht
  have ha (s : ℕ) : den s * (t * exp (-(den s*(t/2))))^2 ≤
      4 * (z * exp (-(den s*z))) := by
    have hh := add_one_le_exp (den s * z)
    have h : den s * z * exp (-(den s*z)) ≤ 1 := by
      rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
      linarith
    have h' := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 4 * z * exp (-(den s*z)))
    unfold z at h'
    unfold z
    linarith only [h']
  apply (sum_le_sum (s := range M) fun s _ => ha s).trans
  rw [← Finset.mul_sum,← Finset.mul_sum]
  linarith only [geometric_den hz M]

lemma scale_control (hF : F ⊆ range N) (he : 0 < η) {t : ℝ} (ht : 0 < t) :
    t * G F (t/2) ^ 2 ≤ η * energy F N + 4/η := by
  rw [G_sq_eq hF]
  refine le_trans ?_ (add_le_add_right (div_le_div_of_nonneg_right (scale_sq (2*N) ht) he.le) _)
  rw [energy,Finset.mul_sum,Finset.mul_sum,Finset.sum_div,← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [mul_left_comm]
  exact endpoint_Young (den_pos s) he

lemma scale_sqrt (hF : F ⊆ range N) (he : 0 < η) {t : ℝ} (ht : 0 < t) :
    √t * G F (t/2) ≤ 1 + η * energy F N + 4/η := by
  have h := sq_nonneg (√t * G F (t/2) - 1/2)
  have heq : (√t * G F (t/2))^2 = t * G F (t/2)^2 := by rw [mul_pow,sq_sqrt ht.le]
  linarith only [h,heq,scale_control hF he ht]

lemma tail_control (hF : F ⊆ range N) (hf : Above F K) (he : 0 < η) :
    (∫ t in cut K..1, G F t ^ 2) ≤ η * energy F N + 4/η := by
  refine le_trans ?_ (scale_control hF he (cut_pos K))
  simp_rw [G_sq_eq hF]
  rw [laplace_sum K (2*N) (reps F), Finset.mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [mul_left_comm]
  by_cases hs : s < K
  · rw [hf.zero hs,zero_mul,zero_mul]
  have hw : 1 / den s ≤ cut K := by
    refine one_div_le_one_div_of_le (pt_pos K) ?_
    have : (K:ℝ) ≤ s := by exact_mod_cast not_lt.mp hs
    unfold den pt
    linarith
  apply mul_le_mul_of_nonneg_left _ (reps_nn _ _)
  rw [laplace_integral K (den_pos s),div_eq_inv_mul,← one_div]
  refine mul_le_mul_of_nonneg_left
    ((sub_le_self _ (exp_pos _).le).trans (exp_le_exp.mpr ?_))
    (one_div_pos.mpr (den_pos s)).le |>.trans
      (mul_le_mul_of_nonneg_right hw (exp_pos _).le)
  linarith [mul_pos (den_pos s) (cut_pos K)]

def boundaryLoss (F : Finset ℕ) (N : ℕ) (η : ℝ) :=
  2 + 2 * η * energy F N + 14/η

lemma localized_second (hF : F ⊆ range N) (hf : Above F K) (he : 0 < η) :
    firstMoment F N ≤ (∫ t in cut N..cut K, G F t ^ 2) + boundaryLoss F N η := by
  have ht := intervalIntegral.integral_add_adjacent_intervals
    (((G_cont F).pow 2).intervalIntegrable (μ := volume) (cut N) (cut K))
    (((G_cont F).pow 2).intervalIntegrable (cut K) 1)
  simp only [Pi.pow_apply] at ht
  unfold boundaryLoss
  have ha := uniform_second hF he
  have hb := tail_control hF hf he
  simp only [div_eq_mul_inv] at ha hb ⊢
  linarith only [ht,ha,hb]

end Erdos749.Angular
