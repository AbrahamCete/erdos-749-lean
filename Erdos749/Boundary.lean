import Erdos749.Envelope

open Finset MeasureTheory Real Filter
open scoped Classical
noncomputable section
namespace Erdos749.Angular

/-!
Diagonal moments and endpoint errors. Successive powers of 2tx differ,
after integration by parts, by the odd factors 1, 3, 5, ...
-/

def gammaTerm (i : ℕ) (x t : ℝ) := (2*(x*t))^i * exp (-(x*t))
def boundary (i : ℕ) (x t : ℝ) := 2 * √t * gammaTerm i x t
def gammaErr (i : ℕ) (x t : ℝ) :=
  (gammaTerm i x t - (oddProd i:ℝ) * exp (-(x*t))) / √t

lemma gamma_int (i N K : ℕ) (x : ℝ) :
    IntervalIntegrable (gammaErr i x) volume (cut N) (cut K) := by
  apply ContinuousOn.intervalIntegrable
  unfold gammaErr gammaTerm
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hx => (sqrt_pos.mpr (band_pos hx)).ne'

lemma boundary_deriv (i : ℕ) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (boundary i x)
      ((2*i+1:ℝ) * gammaErr i x t - gammaErr (i+1) x t) t := by
  have hd : HasDerivAt (fun z => x*z) x t := by
    simpa using (hasDerivAt_id' t).const_mul x
  have h := ((hasDerivAt_sqrt ht.ne').const_mul 2).mul
    (((hd.const_mul 2).pow i).mul hd.neg.exp)
  convert h using 1
  · rfl
  unfold gammaErr gammaTerm
  simp only [Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, oddProd, Int.cast_mul,Int.cast_add,
    Int.cast_ofNat,Int.cast_one,Int.cast_natCast]
  have hs : 0 < √t := sqrt_pos.2 ht
  cases i with
  | zero =>
    norm_num
    field_simp
    rw [sq_sqrt ht.le]
    ring
  | succ i =>
    simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ]
    field_simp
    rw [sq_sqrt ht.le]
    ring

def budgetStep (i : ℕ) : ℝ := 2 * 4^i * (i.factorial:ℝ)

def budgetGamma : ℕ → ℝ
  | 0 => 0
  | i+1 => (2*i+1:ℝ) * budgetGamma i + budgetStep i

lemma budget_nonneg (i : ℕ) : 0 ≤ budgetGamma i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [budgetGamma]; unfold budgetStep; positivity

lemma boundary_bound (i : ℕ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    |boundary i x t| ≤ budgetStep i * (√t * exp (-(x*t/2))) := by
  have h := (div_le_iff₀ (by positivity : 0 < (i.factorial:ℝ))).mp
    (pow_div_factorial_le_exp (x*t/2) (by positivity) i)
  have he : exp (x*t/2) * exp (-(x*t)) = exp (-(x*t/2)) := by
    rw [← exp_add]; congr 1; ring
  unfold boundary gammaTerm budgetStep
  rw [abs_of_nonneg (by positivity),show 2*(x*t) = 4*(x*t/2) by ring,mul_pow,← he]
  linarith only [mul_le_mul_of_nonneg_left h
    (show 0 ≤ 2*√t*4^i*exp (-(x*t)) by positivity)]

lemma gamma_bound (i N K : ℕ) {x : ℝ} (hx : 0 < x) :
    |∫ t in cut N..cut K, gammaErr i x t| ≤
      budgetGamma i * (√(cut K) * exp (-(x*(cut K/2))) + √(cut N) * exp (-(x*(cut N/2)))) := by
  induction i with
  | zero => simp [gammaErr,gammaTerm,oddProd,budgetGamma]
  | succ i ih =>
    let r := 2*(i:ℝ)+1
    have hr : 0 < r := by unfold r; positivity
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := boundary i x) (f' := fun t => r * gammaErr i x t - gammaErr (i+1) x t)
      (fun t ht => boundary_deriv i x (band_pos ht))
      (((gamma_int i N K x).const_mul r).sub (gamma_int (i+1) N K x))
    rw [intervalIntegral.integral_sub ((gamma_int i N K x).const_mul r) (gamma_int (i+1) N K x),
      intervalIntegral.integral_const_mul] at he
    have h₁ := boundary_bound i hx (cut_pos K)
    have h₂ := boundary_bound i hx (cut_pos N)
    rw [mul_div_assoc] at h₁ h₂
    rw [budgetGamma]
    change _ ≤ (r * budgetGamma i + budgetStep i) * _
    obtain ⟨hl,hu⟩ := abs_le.mp ih
    obtain ⟨a,b⟩ := abs_le.mp h₁
    obtain ⟨c,d⟩ := abs_le.mp h₂
    exact abs_le.mpr ⟨by linarith only [he, b,c,mul_le_mul_of_nonneg_left hl hr.le],
      by linarith only [he, a,d,mul_le_mul_of_nonneg_left hu hr.le]⟩

end Erdos749.Angular
