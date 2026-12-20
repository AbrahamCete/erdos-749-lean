import Erdos749.RowWave

/-!
Arcsine functional on the existing angular certificate language.
Write X = 1+cos θ and Y = 1-cos θ for θ uniform on [0,π]. Integrating
the derivative of sin θ X^i Y^j determines every mixed moment.
-/

open Real MeasureTheory
open scoped Classical
noncomputable section
namespace Erdos749.Angular.Dual

def mean (f : ℝ → ℝ) := (∫ t in (0:ℝ)..π, f t) / π

theorem mean_nonneg {f : ℝ → ℝ} (h : ∀ t ∈ Set.Ioo 0 π, 0 ≤ f t) : 0 ≤ mean f := by
  apply div_nonneg _ pi_pos.le
  apply intervalIntegral.integral_nonneg_of_ae_restrict pi_pos.le
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht => h t ht

@[simp] theorem mean_const (c : ℝ) : mean (fun _ => c) = c := by
  simp only [mean, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [Real.pi_pos.ne']

theorem mean_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    mean (fun t => f t + g t) = mean f + mean g := by
  rw [mean, intervalIntegral.integral_add (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _), add_div]
  rfl

theorem mean_scale (c : ℝ) (f : ℝ → ℝ) :
    mean (fun t => c * f t) = c * mean f := by
  simp only [mean, intervalIntegral.integral_const_mul, mul_div_assoc]

def XY (i j : ℕ) (t : ℝ) := (1+cos t)^i * (1-cos t)^j

lemma XY_cont (i j : ℕ) : Continuous (XY i j) := by unfold XY; fun_prop

lemma XY_deriv (i j : ℕ) (t : ℝ) : HasDerivAt (fun u => sin u * XY i j u)
    (((i:ℝ)+j+1) * XY (i+1) j t + (-(2*(i:ℝ)+1)) * XY i j t) t := by
  have hp := ((hasDerivAt_cos t).const_add (1:ℝ)).pow i
  have hm := ((hasDerivAt_cos t).const_sub (1:ℝ)).pow j
  have h := (hasDerivAt_sin t).mul (hp.mul hm)
  simp only [Pi.pow_apply] at h
  convert h using 1
  · rfl
  simp only [XY, Pi.mul_apply, Pi.pow_apply]
  have hxy : sin t ^ 2 = (1 + cos t) * (1 - cos t) := by
    nlinarith [sin_sq_add_cos_sq t]
  have hx : (i:ℝ) * (1+cos t)^(i-1) * (1+cos t) = i * (1+cos t)^i := by
    cases i <;> simp [pow_succ, mul_assoc]
  have hy : (j:ℝ) * (1-cos t)^(j-1) * (1-cos t) = j * (1-cos t)^j := by
    cases j <;> simp [pow_succ, mul_assoc]
  rw [pow_succ (1+cos t) i]
  linear_combination
    ((i:ℝ) * (1+cos t)^(i-1) * (1-cos t)^j -
     (j:ℝ) * (1+cos t)^i * (1-cos t)^(j-1)) * hxy +
     ((1-cos t)^j * (1-cos t)) * hx - ((1+cos t)^i * (1+cos t)) * hy

theorem XY_step (i j : ℕ) :
    ((i:ℝ)+j+1) * mean (XY (i+1) j) = (2*(i:ℝ)+1) * mean (XY i j) ∧
    ((i:ℝ)+j+1) * mean (XY i (j+1)) = (2*(j:ℝ)+1) * mean (XY i j) := by
  let f := fun t => ((i:ℝ)+j+1) * XY (i+1) j t + (-(2*(i:ℝ)+1)) * XY i j t
  have hc : Continuous f :=
    (continuous_const.mul (XY_cont _ _)).add (continuous_const.mul (XY_cont _ _))
  have hz : mean f = 0 := by
    rw [mean, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => XY_deriv i j t)
      (hc.intervalIntegrable _ _)]
    simp
  unfold f at hz
  rw [mean_add (f := fun t => ((i:ℝ)+j+1) * XY (i+1) j t)
    (g := fun t => (-(2*(i:ℝ)+1)) * XY i j t)
    (continuous_const.mul (XY_cont _ _)) (continuous_const.mul (XY_cont _ _)),
    mean_scale, mean_scale] at hz
  have ha : mean (XY (i+1) j) + mean (XY i (j+1)) = 2 * mean (XY i j) := by
    rw [← mean_add (XY_cont _ _) (XY_cont _ _), ← mean_scale]
    congr 1
    funext t
    unfold XY
    rw [pow_succ, pow_succ (1-cos t)]
    ring
  exact ⟨by linarith, by linarith [congrArg (fun x => ((i:ℝ)+j+1)*x) ha]⟩

theorem XY_moment (i j : ℕ) :
    ((i+j).factorial:ℝ) * mean (XY i j) = (oddProd i:ℝ) * oddProd j := by
  induction i with
  | zero =>
    induction j with
    | zero =>
      rw [show XY 0 0 = fun _ => 1 by funext t; simp [XY], mean_const]
      norm_num [oddProd]
    | succ j ih =>
      rw [Nat.add_succ, Nat.factorial_succ, show oddProd (j+1) = (2*(j:ℤ)+1)*oddProd j by rfl]
      push_cast
      linear_combination
        ((0+j).factorial:ℝ) * (XY_step 0 j).2 + (2*(j:ℝ)+1) * ih
  | succ i ih =>
    rw [Nat.succ_add, Nat.factorial_succ, show oddProd (i+1) = (2*(i:ℤ)+1)*oddProd i by rfl]
    push_cast
    linear_combination
      ((i+j).factorial:ℝ) * (XY_step i j).1 + (2*(i:ℝ)+1) * ih

def mark (t : ℝ) := (cos t)^2

lemma mark_cont : Continuous mark := by unfold mark; fun_prop

lemma mark_mem {t : ℝ} (ht : t ∈ Set.Ioo 0 π) : mark t ∈ Set.Ico (0:ℝ) 1 :=
  ⟨sq_nonneg _, by
    unfold mark
    nlinarith [sin_sq_add_cos_sq t, sq_pos_of_pos (sin_pos_of_mem_Ioo ht)]⟩

def expect (p : P) := mean fun t => val p (mark t)

theorem moment (i j : ℕ) :
    ((i+j).factorial:ℝ) * expect (sym i j) = (oddProd i:ℝ) * oddProd j := by
  have h : (fun t => val (sym i j) (mark t)) =
      fun t => (1/2:ℝ) * (XY i j t + XY j i t) := by
    funext t
    let x := (1+cos t)/2
    let y := (1-cos t)/2
    rw [show mark t = (x-y)^2 by unfold mark x y; ring, val_sym i j x y (by unfold x y; ring),
      show 2*x = 1+cos t by unfold x; ring, show 2*y = 1-cos t by unfold y; ring]
    unfold XY
    ring
  rw [expect, h, mean_scale, mean_add (XY_cont _ _) (XY_cont _ _)]
  have he := XY_moment j i
  rw [Nat.add_comm] at he
  linarith [XY_moment i j]

end Erdos749.Angular.Dual
