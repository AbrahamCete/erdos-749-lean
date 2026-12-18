import Erdos749.Laplace

open Finset MeasureTheory Real
noncomputable section
namespace Erdos749

/-!
On the diagonal the weighted kernel has logarithmic mean 37/2 relative
to the Laplace transform. An explicit primitive avoids a Tauberian
hypothesis on the distribution of the points.
-/

def primitive (x t : ℝ) :=
  √t * exp (-(x*t)) * (-11 - 2*(x*t) - 4*(x*t)^2)

def discrepancy (x t : ℝ) :=
  (wave x x t - 37/2 * exp (-(x*t))) / √t

lemma primitive_deriv (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (primitive x) (discrepancy x t) t := by
  have hd : HasDerivAt (fun z => x*z) x t := by
    simpa using (hasDerivAt_id' t).const_mul x
  have h := ((hasDerivAt_sqrt ht.ne').mul hd.neg.exp).mul
    (((hd.const_mul 2).const_sub (-11)).sub ((hd.pow 2).const_mul 4))
  convert h using 1
  · rfl
  unfold discrepancy wave W
  simp only [Pi.neg_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
  rw [show (x+x)/2 = x by ring]
  have hs : 0 < √t := sqrt_pos.2 ht
  field_simp
  rw [sq_sqrt ht.le]
  ring

lemma pos_cut {N : ℕ} {t : ℝ} (ht : t ∈ Set.uIcc (cut N) 1) : 0 < t := by
  rw [Set.uIcc_of_le (cut_le N)] at ht
  exact (cut_pos N).trans_le ht.1

lemma discrepancy_int (N : ℕ) (x : ℝ) : IntervalIntegrable (discrepancy x) volume (cut N) 1 := by
  apply ContinuousOn.intervalIntegrable
  unfold discrepancy wave W
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  exact fun _ ht => (sqrt_pos.2 (pos_cut ht)).ne'

lemma end_bound {x : ℝ} (hx : 0 < x) : -80 * exp (-(x*(1/2))) ≤ primitive x 1 := by
  have h1 := add_one_le_exp (x/2)
  have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ x/4+1) (add_one_le_exp (x/4)) 2
  rw [sq (exp _), ← exp_add, show x/4+x/4 = x/2 by ring] at h2
  have he : 11 + 2*x + 4*x^2 ≤ 80 * exp (x/2) := by
    linarith
  unfold primitive
  rw [sqrt_one, one_mul, mul_one, show -(x*(1/2)) = x/2 + -x by ring, exp_add]
  linarith only [mul_le_mul_of_nonneg_right he (exp_pos (-x)).le]

lemma discrepancy_bound (N : ℕ) {x : ℝ} (hx : 0 < x) :
    -80 * exp (-(x*(1/2))) ≤ ∫ t in cut N..1, discrepancy x t := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => primitive_deriv x (pos_cut ht)) (discrepancy_int N x)]
  apply (end_bound hx).trans
  rw [le_sub_iff_add_le, add_le_iff_nonpos_right]
  unfold primitive
  have h := cut_pos N
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith [sq_nonneg (x * cut N)])

def deviation (F : Finset ℕ) (t : ℝ) :=
  (diagonal F t - 37/2 * G F t) / √t

lemma deviation_eq (F : Finset ℕ) (t : ℝ) :
    deviation F t = ∑ a ∈ F, discrepancy (pt a) t := by
  rw [deviation, G, diagonal, Finset.mul_sum, ← sum_sub_distrib, Finset.sum_div]
  rfl

lemma deviation_int (F : Finset ℕ) (N : ℕ) :
    IntervalIntegrable (deviation F) volume (cut N) 1 := by
  apply ContinuousOn.intervalIntegrable
  unfold deviation diagonal G wave W
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  exact fun _ ht => (sqrt_pos.2 (pos_cut ht)).ne'

theorem deviation_lower {F : Finset ℕ} {N : ℕ} (hF : F ⊆ range N) :
    -160 ≤ ∫ t in cut N..1, deviation F t := by
  have ha := sum_le_sum_of_subset_of_nonneg hF
    (f := fun i => exp (-(pt i*(1/2)))) (fun _ _ _ => (exp_pos _).le)
  simp_rw [deviation_eq]
  rw [intervalIntegral.integral_finsetSum (f := fun a => discrepancy (pt a))
    (fun a _ => discrepancy_int _ (pt a))]
  apply le_trans _ (sum_le_sum (s := F) fun a _ => discrepancy_bound N (pt_pos a))
  rw [← Finset.mul_sum]
  linarith [geometric_pt (1/2) N]

lemma diagonal_cont (F : Finset ℕ) : Continuous (diagonal F) := by
  unfold diagonal wave W
  fun_prop

theorem diagonal_le (F : Finset ℕ) (N : ℕ) :
    (∫ t in cut N..1, diagonal F t ^ 2) ≤ diagTerm F := by
  rw [intervalIntegral.integral_of_le (cut_le N)]
  exact setIntegral_mono_set (diagonal_int F) (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall fun _ ht => (cut_pos N).trans ht.1)

end Erdos749
