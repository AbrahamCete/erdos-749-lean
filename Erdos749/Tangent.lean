import Erdos749.Diagonal

open Finset MeasureTheory Real
noncomputable section
namespace Erdos749

/-!
A supporting plane for the two contributions. This choice retains
fluctuations of the Laplace transform instead of assuming regular growth.
-/

def gain : ℝ := 1369 / 1260

def slope (b : ℝ) := √((b - gain) / 2)
def price (b : ℝ) := (b - gain)^2 / 4

lemma slope_sq {b : ℝ} (hb : 4 ≤ b) : slope b ^ 2 = (b - gain) / 2 :=
  sq_sqrt (by unfold gain; linarith)

lemma tangent {b X D : ℝ} (hb : 4 ≤ b) (hx : 0 ≤ X) :
    b * X^2 + 37 * slope b / 315 * (D - 37/2 * X) ≤
    D^2 / 315 + X^4 + price b := by
  let u := slope b
  have hu : 0 ≤ u := sqrt_nonneg _
  have hs : u^2 = (b - gain) / 2 := slope_sq hb
  have ht : gain ≤ u^2 := by unfold gain at *; linarith
  have hh : 0 ≤ (X+u)^2 - gain := by nlinarith
  have h₁ : b = 2*u^2 + gain := by linarith
  have h₂ : price b = u^4 := by unfold price; rw [h₁]; ring
  change b * X^2 + 37 * u / 315 * _ ≤ _
  rw [h₂, h₁]
  unfold gain at *
  linarith only [sq_nonneg (D-37/2*u), mul_nonneg (sq_nonneg (X-u)) hh]

lemma tangent_at (F : Finset ℕ) {b t : ℝ} (hb : 4 ≤ b) (ht : 0 < t) :
    b * G F t ^ 2 + 37 * slope b / 315 * deviation F t ≤
      1/315 * diagonal F t ^ 2 + t * G F t ^ 4 + price b * t⁻¹ := by
  have hs := sqrt_pos.2 ht
  have h := tangent (D := √t * diagonal F t) hb (mul_nonneg hs.le (G_nn F t))
  rw [mul_pow, mul_pow, mul_pow, show √t ^ 4 = t^2 by
    rw [show 4 = 2*2 by rfl, pow_mul, sq_sqrt ht.le], sq_sqrt ht.le] at h
  have hev : t * deviation F t = √t * (diagonal F t - 37/2 * G F t) := by
    unfold deviation
    field_simp
    rw [sq_sqrt ht.le, mul_comm]
  apply le_of_mul_le_mul_left _ ht
  linarith only [h, congrArg (fun x => (37 * slope b / 315) * x) hev,
    congrArg (fun x => price b * x) (mul_inv_cancel₀ ht.ne')]

lemma log_integral (N : ℕ) : (∫ t in cut N..1, t⁻¹) = log (pt N) := by
  rw [integral_inv (fun h => lt_irrefl _ (pos_cut h)), cut, one_div, one_div, inv_inv]

lemma log_int (N : ℕ) : IntervalIntegrable (fun t => t⁻¹) volume (cut N) 1 :=
  (continuousOn_id.inv₀ (fun _ ht => (pos_cut ht).ne')).intervalIntegrable

lemma integrated_tangent (F : Finset ℕ) (N : ℕ) {b : ℝ} (hb : 4 ≤ b) :
    b * (∫ t in cut N..1, G F t ^ 2) +
      37 * slope b / 315 * (∫ t in cut N..1, deviation F t) ≤
    1/315 * (∫ t in cut N..1, diagonal F t ^ 2) +
      (∫ t in cut N..1, t * G F t ^ 4) + price b * log (pt N) := by
  have h₁ := (((G_cont F).pow 2).intervalIntegrable (μ := volume) (cut N) 1).const_mul b
  have h₂ := (deviation_int F N).const_mul (37 * slope b / 315)
  have h₃ := (((diagonal_cont F).pow 2).intervalIntegrable (μ := volume) (cut N) 1).const_mul (1/315 : ℝ)
  have h₄ : IntervalIntegrable (fun t => t * G F t ^ 4) volume (cut N) 1 :=
    (continuous_id.mul ((G_cont F).pow _)).intervalIntegrable _ _
  have h₅ := (log_int N).const_mul (price b)
  have h := intervalIntegral.integral_mono_on (cut_le N) (h₁.add h₂) ((h₃.add h₄).add h₅)
    (fun t ht => tangent_at F hb ((cut_pos _).trans_le ht.1))
  rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_add (h₃.add h₄) h₅,
      intervalIntegral.integral_add h₃ h₄] at h
  simpa only [intervalIntegral.integral_const_mul, log_integral, Pi.pow_apply] using h

lemma pt_succ (n : ℕ) : pt (n+1) = den n := by unfold pt den; push_cast; ring

lemma log_bounds (n : ℕ) :
    1 / den n ≤ log (pt (n+1)) - log (pt n) ∧
    log (pt (n+1)) - log (pt n) ≤ 1 / pt n := by
  rw [pt_succ]
  have hx := pt_pos n
  have hy := den_pos n
  have he : den n = pt n + 1 := by unfold pt den; ring
  constructor
  · have h := log_le_sub_one_of_pos (div_pos hx hy)
    rw [log_div hx.ne' hy.ne'] at h
    linarith [show pt n / den n + 1 / den n = 1 by rw [← add_div, ← he, div_self hy.ne']]
  · have h := log_le_sub_one_of_pos (div_pos hy hx)
    rw [log_div hy.ne' hx.ne'] at h
    linarith [show den n / pt n = 1 + 1 / pt n by rw [he, add_div, div_self hx.ne']]

lemma harmonic_le (N : ℕ) : ∑ s ∈ range N, 1 / den s ≤ log (pt N) := by
  apply (sum_le_sum (s := range N) fun i _ => (log_bounds i).1).trans
  rw [sum_range_sub (fun i => log (pt i))]
  simp [pt]

lemma harmonic_ge (N : ℕ) : log (pt N) - 1 ≤ ∑ s ∈ range N, 1 / den s := by
  have h := sum_le_sum (s := range N) fun i _ => (log_bounds i).2
  rw [sum_range_sub (fun i => log (pt i)), show pt 0 = 1 by simp [pt], log_one, sub_zero] at h
  have hd := sum_range_sub' (fun i => 1 / pt i) N
  simp only [pt_succ, sum_sub_distrib, show pt 0 = 1 by simp [pt]] at hd
  linarith [one_div_pos.mpr (pt_pos N)]

end Erdos749
