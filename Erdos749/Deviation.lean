import Erdos749.Boundary

open Finset MeasureTheory Real Filter
open scoped Classical
noncomputable section
namespace Erdos749.Angular

def rowErr (w : Row) (x t : ℝ) :=
  (signal w x x t - (rowMean w:ℝ) * exp (-(x*t))) / √t

def rowBudget (w : Row) := agg w fun a => |(a.2.2:ℝ)| * budgetGamma (deg a)

lemma rowBudget_nn (w : Row) : 0 ≤ rowBudget w :=
  agg_nonneg _ _ fun _ => mul_nonneg (abs_nonneg _) (budget_nonneg _)

lemma signal_cons (a : Term) (w : Row) (x t : ℝ) :
    signal (a::w) x x t = a.2.2 * gammaTerm (deg a) x t + signal w x x t := by
  simp only [signal,wt,agg_cons,monomial,powers,deg,gammaTerm,show (x+x)/2 = x by ring,
    pow_add, mul_comm t x]
  ring

lemma rowErr_cons (a : Term) (w : Row) (x t : ℝ) :
    rowErr (a::w) x t = (a.2.2:ℝ) * gammaErr (deg a) x t + rowErr w x t := by
  simp only [rowErr,signal_cons,rowMean,List.map_cons,List.sum_cons,Int.cast_add,Int.cast_mul,gammaErr]
  ring

lemma signal_cont (w : Row) (x : ℝ) : Continuous (signal w x x) := by
  induction w with
  | nil =>
    rw [show signal [] x x = fun _ => 0 by funext t; simp [signal,wt]]
    exact continuous_const
  | cons a w ih =>
    rw [show signal (a::w) x x = fun t => a.2.2 * gammaTerm (deg a) x t + signal w x x t by
      funext t; exact signal_cons _ _ _ _]
    unfold gammaTerm
    fun_prop

lemma rowErr_int (w : Row) (x : ℝ) (N K : ℕ) :
    IntervalIntegrable (rowErr w x) volume (cut N) (cut K) := by
  apply ContinuousOn.intervalIntegrable
  unfold rowErr
  have hc := signal_cont w x
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hx => (sqrt_pos.mpr (band_pos hx)).ne'

lemma rowErr_bound (w : Row) {x : ℝ} (hx : 0 < x) (N K : ℕ) :
    |∫ t in cut N..cut K, rowErr w x t| ≤ rowBudget w * (√(cut K) * exp (-(x*(cut K/2))) + √(cut N) * exp (-(x*(cut N/2)))) := by
  induction w with
  | nil => simp [rowErr,rowBudget,signal,wt,rowMean]
  | cons a w ih =>
    simp_rw [rowErr_cons]
    rw [intervalIntegral.integral_add ((gamma_int (deg a) N K x).const_mul _) (rowErr_int w x N K),
      intervalIntegral.integral_const_mul, rowBudget,agg_cons,add_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (gamma_bound _ _ _ hx) (abs_nonneg _)) ih

def rowDelta (w : Row) (F : Finset ℕ) (t : ℝ) :=
  ((pulse w).diagonal F t - (rowMean w:ℝ)*G F t) / √t

lemma rowDelta_eq (w : Row) (F : Finset ℕ) (t : ℝ) :
    rowDelta w F t = ∑ a ∈ F, rowErr w (pt a) t := by
  rw [rowDelta,Pulse.diagonal,G,Finset.mul_sum,← sum_sub_distrib,Finset.sum_div]; rfl

lemma diag_cont (w : Row) (F : Finset ℕ) : Continuous ((pulse w).diagonal F) :=
  continuous_finsetSum _ fun _ _ => signal_cont _ _

lemma delta_int (w : Row) (F : Finset ℕ) (N K : ℕ) :
    IntervalIntegrable (rowDelta w F) volume (cut N) (cut K) := by
  apply ContinuousOn.intervalIntegrable
  unfold rowDelta
  have hc := diag_cont w F
  have hg := G_cont F
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hx => (sqrt_pos.mpr (band_pos hx)).ne'

theorem delta_bound (w : Row) {F : Finset ℕ} {N : ℕ} (hF : F ⊆ range N) {η : ℝ} (he : 0 < η)
    (K : ℕ) :
    |∫ t in cut N..cut K, rowDelta w F t| ≤ rowBudget w * boundaryLoss F N η := by
  simp_rw [rowDelta_eq]
  rw [intervalIntegral.integral_finsetSum (f := fun a => rowErr w (pt a))
    (fun a _ => rowErr_int _ _ _ _)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun a _ => rowErr_bound w (pt_pos a) N K)).trans ?_)
  rw [← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (rowBudget_nn w)
  have ha := scale_sqrt hF he (cut_pos K)
  have hb := scale_sqrt hF he (cut_pos N)
  unfold G at ha hb
  unfold boundaryLoss
  simp only [div_eq_mul_inv] at ha hb ⊢
  linarith only [ha,hb,inv_pos.mpr he]

end Erdos749.Angular
