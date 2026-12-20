import Erdos749.Arcsine

/-! Positive linear tests on the angular certificate lists. -/

open Real MeasureTheory
open scoped Classical
noncomputable section
namespace Erdos749.Angular.Dual

def rowAvg (g : Grid) (x : ℝ) := mean fun t => onGrid g x (mark t)
def joint (g : Grid) := mean fun t => rowAvg g (mark t)

lemma rowAvg_cont (g : Grid) : Continuous (rowAvg g) := by
  induction g with
  | nil =>
    have h : rowAvg [] = fun _ => 0 := by funext x; simp [rowAvg, onGrid]
    rw [h]; exact continuous_const
  | cons p g ih =>
    have h : rowAvg (p::g) = fun x => expect p + x * rowAvg g x := by
      funext x
      have hc : Continuous (fun t => onGrid g x (mark t)) :=
        (grid_cont g).comp (continuous_const.prodMk mark_cont)
      unfold rowAvg expect
      simp only [onGrid]
      rw [mean_add (f := fun t => val p (mark t)) (g := fun t => x * onGrid g x (mark t))
        ((val_cont _).comp mark_cont) (continuous_const.mul hc), mean_scale]
    rw [h]
    exact continuous_const.add (continuous_id.mul ih)

lemma expect_nonneg {p : P} (h : ∀ x ∈ Set.Ico (0:ℝ) 1, 0 ≤ val p x) : 0 ≤ expect p :=
  mean_nonneg fun _ ht => h _ (mark_mem ht)

lemma joint_nonneg {g : Grid}
    (h : ∀ x ∈ Set.Ico (0:ℝ) 1, ∀ y ∈ Set.Ico (0:ℝ) 1, 0 ≤ onGrid g x y) :
    0 ≤ joint g :=
  mean_nonneg fun _ ht => mean_nonneg fun _ hu => h _ (mark_mem ht) _ (mark_mem hu)

@[simp] theorem expect_one (a : ℤ) : expect [a] = a := by simp [expect, val]
@[simp] theorem joint_one (a : ℤ) : joint [[a]] = a := by simp [joint, rowAvg, onGrid, val]
@[simp] theorem expect_add (p q : P) : expect (plus p q) = expect p + expect q := by
  simp only [expect, val_plus]
  exact mean_add ((val_cont p).comp mark_cont) ((val_cont q).comp mark_cont)

@[simp] theorem joint_add (g k : Grid) : joint (plusG g k) = joint g + joint k := by
  have h (x) : rowAvg (plusG g k) x = rowAvg g x + rowAvg k x := by
    simp only [rowAvg, grid_plus]
    exact mean_add ((grid_cont g).comp (continuous_const.prodMk mark_cont))
      ((grid_cont k).comp (continuous_const.prodMk mark_cont))
  simp only [joint, h]
  exact mean_add ((rowAvg_cont g).comp mark_cont) ((rowAvg_cont k).comp mark_cont)

@[simp] theorem expect_mul (a : ℤ) (p : P) : expect (times a p) = (a:ℝ) * expect p := by
  simp only [expect, val_times, mean_scale]

@[simp] theorem joint_mul (a : ℤ) (g : Grid) : joint (timesG a g) = (a:ℝ) * joint g := by
  simp only [joint, rowAvg, grid_times, mean_scale]

@[simp] theorem joint_tensor (p q : P) : joint (tensor p q) = expect p * expect q := by
  simp only [joint, rowAvg, grid_tensor, expect, mean_scale]
  simp only [mean, intervalIntegral.integral_mul_const]
  ring

variable {α : Type}

@[simp] theorem expect_sum (l : List α) (f : α → P) :
    expect (sumP l f) = agg l fun a => expect (f a) := by
  induction l with
  | nil => simp [sumP_nil, expect, val]
  | cons a l ih => rw [sumP_cons, expect_add, agg_cons, ih]

@[simp] theorem joint_sum (l : List α) (f : α → Grid) :
    joint (sumG l f) = agg l fun a => joint (f a) := by
  induction l with
  | nil => simp [sumG_nil, joint, rowAvg, onGrid]
  | cons a l ih => rw [sumG_cons, joint_add, agg_cons, ih]

lemma agg_pos (l : List α) {f : α → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ agg l f := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => rw [agg_cons]; exact add_nonneg (h a) ih

lemma rowMean_agg (w : Row) : (rowMean w:ℝ) = agg w fun a => (a.2.2:ℝ) * oddProd (deg a) := by
  simp [rowMean, agg, Function.comp_def]

theorem expect_diag (w : Row) : expect (rowDiag w) = (rowMean w:ℝ)^2 := by
  simp only [rowDiag, expect_sum, expect_mul, coef, Int.cast_mul, Int.cast_natCast,
    mul_assoc, moment, rowMean_agg, sq, ← agg_mul, ← mul_agg]
  refine congrArg (agg w) (funext fun a => congrArg (agg w) (funext fun b => ?_))
  ring

end Erdos749.Angular.Dual
