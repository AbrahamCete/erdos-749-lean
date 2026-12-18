import Erdos749.Energy

open Finset MeasureTheory Real
noncomputable section
namespace Erdos749

/-! Laplace control of the two terms entering the finite energy split. -/

def cut (N : ℕ) : ℝ := 1 / pt N

lemma pt_pos (i : ℕ) : 0 < pt i := lt_of_lt_of_le one_pos (pt_ge i)
lemma cut_pos (N : ℕ) : 0 < cut N := one_div_pos.mpr (pt_pos N)
lemma cut_le (N : ℕ) : cut N ≤ 1 := (div_le_iff₀ (pt_pos N)).mpr (by simpa using pt_ge N)

lemma G_nn (F : Finset ℕ) (t : ℝ) : 0 ≤ G F t :=
  sum_nonneg fun _ _ => (exp_pos _).le

lemma G_cont (F : Finset ℕ) : Continuous (G F) := by
  unfold G
  fun_prop

lemma geometric_pt (t : ℝ) (N : ℕ) :
    t * ∑ i ∈ range N, exp (-(pt i*t)) ≤ 1 := by
  rw [Finset.mul_sum]
  have h (i : ℕ) : t * exp (-(pt i*t)) ≤
      exp (-((i:ℝ)*t)) - exp (-((↑(i+1 : ℕ) : ℝ)*t)) := by
    have he := mul_le_mul_of_nonneg_right (add_one_le_exp t) (exp_pos (-(pt i*t))).le
    rw [← exp_add, show t + -(pt i*t) = -((i:ℝ)*t) by unfold pt; ring] at he
    push_cast
    unfold pt at *
    linarith
  apply (sum_le_sum (s := range N) fun i _ => h i).trans
  rw [sum_range_sub' (fun i => exp (-((i:ℝ)*t)))]
  simpa using (exp_pos (-((N:ℝ)*t))).le

lemma geometric_den {t : ℝ} (ht : 0 < t) (N : ℕ) :
    t * ∑ i ∈ range N, exp (-(den i*t)) ≤ 1 := by
  apply le_trans _ (geometric_pt t N)
  gcongr with i
  unfold den pt
  linarith

lemma G_bound {F : Finset ℕ} {N : ℕ} {C t : ℝ} (hF : F ⊆ range N)
    (hc : BoundedRep F C) (ht : 0 < t) : t * G F t ^ 2 ≤ C := by
  rw [G_sq_eq hF]
  calc
    _ ≤ t * ∑ s ∈ range (2*N), C * exp (-(den s*t)) := by
      gcongr with s
      exact hc s
    _ = C * (t * ∑ s ∈ range (2*N), exp (-(den s*t))) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ C := mul_le_of_le_one_right ((reps_nn F 0).trans (hc 0)) (geometric_den ht _)

lemma mean_lower {F : Finset ℕ} {N H : ℕ} {t : ℝ} (hF : F ⊆ range N)
    (hp : 0 < H) (ht : 0 < t) :
    G F t ^ 2 * exp (-((H:ℝ)*t)) ≤
    ∑ s ∈ range (2*N+H), meanReps F H s * exp (-(den s*t)) := by
  unfold meanReps
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, le_div_iff₀ (by positivity : 0 < (H:ℝ)),
      ← group_count (shift_range hF H) (fun s => exp (-(den s*t))), sum_product_right]
  calc
    _ = ∑ _ ∈ range H, G F t ^ 2 * exp (-((H:ℝ)*t)) := by simp [mul_comm]
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      rw [G_sq, Finset.sum_mul]
      refine sum_le_sum fun p _ => ?_
      rw [← exp_add, exp_le_exp]
      have h : (i:ℝ) ≤ H := by exact_mod_cast (mem_range.mp hi).le
      unfold den shifted
      push_cast
      nlinarith

lemma cs_laplace {t : ℝ} (ht : 0 < t) (N : ℕ) (r : ℕ → ℝ) :
    t * (∑ s ∈ range N, r s * exp (-(den s*t))) ^ 2 ≤
    ∑ s ∈ range N, r s ^ 2 * exp (-(den s*t)) := by
  have hc := sum_sq_le_sum_mul_sum_of_sq_le_mul (range N)
    (r := fun s => r s * exp (-(den s*t))) (f := fun s => exp (-(den s*t)))
    (g := fun s => r s ^ 2 * exp (-(den s*t)))
    (fun _ _ => by positivity) (fun _ _ => by positivity) (fun _ _ => le_of_eq (by ring))
  apply (mul_le_mul_of_nonneg_left hc ht.le).trans
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (sum_nonneg fun _ _ => by positivity) (geometric_den ht N)

lemma laplace_integral (N : ℕ) {x : ℝ} (hx : 0 < x) :
    (∫ t in cut N..1, exp (-(x*t))) = (exp (-(x * cut N)) - exp (-x)) / x := by
  have hd (t : ℝ) : HasDerivAt (fun z => exp (-(x*z))/(-x)) (exp (-(x*t))) t := by
    convert ((((hasDerivAt_id' t).const_mul x).neg.exp).div_const (-x)) using 1
    field_simp
    rfl
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        ((by fun_prop : Continuous (fun t : ℝ => exp (-(x*t)))).intervalIntegrable _ _)]
  ring_nf

lemma laplace_le (N : ℕ) {x : ℝ} (hx : 0 < x) :
    (∫ t in cut N..1, exp (-(x*t))) ≤ 1 / x := by
  rw [laplace_integral N hx]
  gcongr
  exact (sub_le_self _ (exp_pos _).le).trans (exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg hx.le (cut_pos _).le)))

lemma laplace_ge (N : ℕ) {x : ℝ} (hx : 0 < x) :
    1 / x ≤ (∫ t in cut N..1, exp (-(x*t))) + (cut N + 1 / x^2) := by
  rw [laplace_integral N hx, exp_neg x]
  have h : (exp x)⁻¹ ≤ 1 / x := by
    rw [← one_div]
    exact one_div_le_one_div_of_le hx (by linarith [add_one_le_exp x])
  have he := add_one_le_exp (-(x * cut N))
  apply le_trans _ (add_le_add_left (div_le_div_of_nonneg_right
    (sub_le_sub he h) hx.le) (cut N + 1/x^2))
  field_simp
  linarith

lemma laplace_sum (N M : ℕ) (r : ℕ → ℝ) :
    (∫ t in cut N..1, ∑ s ∈ range M, r s * exp (-(den s*t))) =
    ∑ s ∈ range M, r s * ∫ t in cut N..1, exp (-(den s*t)) := by
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul]
  · intro s _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

end Erdos749
