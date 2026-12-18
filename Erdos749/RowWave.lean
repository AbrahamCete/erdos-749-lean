import Erdos749.Data
import Erdos749.Routing

open Finset MeasureTheory Real Filter
open scoped Classical
noncomputable section
namespace Erdos749.Angular

/-!
Interpret the two crossed and uncrossed kernels. The gamma integral
produces the factorial appearing in each coefficient of the tables.
-/

def signal (w : Row) (x y t : ℝ) :=
  wt w (t*x) (t*y) * exp (-((x+y)/2*t))

def cooked (w : Row) (x y u v : ℝ) :=
  let m := mid x y u v
  form w (x/m) (y/m) (u/m) (v/m) / m

lemma mono_scale (a : Term) (x y t : ℝ) :
    monomial a (t*x) (t*y) = monomial a x y * t ^ deg a := by
  unfold monomial powers deg
  rw [show 2*(t*x) = 2*x*t by ring, show 2*(t*y) = 2*y*t by ring, mul_pow, mul_pow, pow_add]
  ring

lemma agg_integrable {α : Type} (l : List α) (f : α → ℝ → ℝ)
    (h : ∀ a, Integrable (f a) ray) :
    Integrable (fun t => agg l fun a => f a t) ray := by
  induction l with
  | nil => exact integrable_zero _ _ _
  | cons a l ih => simp only [agg_cons]; exact (h a).add ih

lemma agg_integral {α : Type} (l : List α) (f : α → ℝ → ℝ)
    (h : ∀ a, Integrable (f a) ray) :
    (∫ t, (agg l fun a => f a t) ∂ray) = agg l fun a => ∫ t, f a t ∂ray := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [agg_cons]; rw [integral_add (h a) (agg_integrable l f h), ih]

lemma signal_result (w : Row) {x y u v : ℝ} (hm : 0 < mid x y u v) :
    Integrable (fun t => signal w x y t * signal w u v t) ray ∧
    (∫ t, signal w x y t * signal w u v t ∂ray) = cooked w x y u v := by
  let m := mid x y u v
  let f (a b : Term) (t : ℝ) :=
    (monomial a x y * monomial b u v) * (t^(deg a+deg b) * exp (-(m*t)))
  have he : (fun t => signal w x y t * signal w u v t) =
      fun t => agg w fun a => agg w fun b => f a b t := by
    funext t
    unfold signal wt
    rw [mul_mul_mul_comm, ← exp_add, show -((x+y)/2*t) + -((u+v)/2*t) =
      -(m*t) by unfold m mid; ring, ← agg_mul]
    simp_rw [← mul_agg, ← agg_mul]
    refine congrArg (agg w) (funext fun a => congrArg (agg w) (funext fun b => ?_))
    rw [mono_scale, mono_scale]
    unfold f
    rw [pow_add]; ring
  have hint (a b : Term) : Integrable (f a b) ray :=
    (moment_int _ hm).const_mul _
  rw [he]
  have hi (a) := agg_integrable w (f a) (hint a)
  refine ⟨agg_integrable w _ hi,?_⟩
  rw [agg_integral w _ hi]
  change _ = form w (x/m) (y/m) (u/m) (v/m) / m
  rw [div_eq_mul_inv, form, ← agg_mul]
  refine congrArg (agg w) (funext fun a => ?_)
  rw [agg_integral w _ (hint a), ← agg_mul]
  refine congrArg (agg w) (funext fun b => ?_)
  unfold f
  rw [integral_const_mul, moment _ hm]
  change _ = (coef a b:ℝ) * (powers a (x/m) (y/m) * powers b (u/m) (v/m)) * m⁻¹
  unfold coef monomial powers
  push_cast
  change _ * (_ / m^(deg a + deg b+1)) = _
  rw [pow_succ, pow_add (m:ℝ) (deg a) (deg b)]
  simp only [deg, pow_add, ← mul_div_assoc, div_pow]
  ring

def pulse (w : Row) : Pulse where
  wave := signal w
  pairMoment := cooked w
  wave_int h := (signal_result w h).1
  wave_integral h := (signal_result w h).2

def location (p : Pair) :=
  (pt p.1 / den (total p) - pt p.2 / den (total p)) ^ 2

lemma location_mem (p : Pair) : location p ∈ Set.Ico (0:ℝ) 1 := by
  have hd := den_pos (total p)
  have he := pt_total p
  have h₁ := div_pos (show 0 < pt p.1 by linarith [pt_ge p.1]) hd
  have h₂ := div_pos (show 0 < pt p.2 by linarith [pt_ge p.2]) hd
  have ht : pt p.1 / den (total p) + pt p.2 / den (total p) = 1 := by
    rw [← add_div, he, div_self hd.ne']
  unfold location
  exact ⟨sq_nonneg _,by nlinarith [mul_pos h₁ h₂]⟩

lemma location_swap (p : Pair) : location p.swap = location p := by
  simp only [location, total, Prod.swap, add_comm p.2 p.1, sub_sq_comm]

lemma pair_one (p : Pair) : pt p.1 / den (total p) + pt p.2 / den (total p) = 1 := by
  rw [← add_div, pt_total, div_self (den_pos _).ne']

lemma row_edge (w : Row) (p q : Pair) (h : total p = total q) :
    (pulse w).edge p q = onGrid (rowGrid w) (location p) (location q) / den (total p) := by
  have hx := pt_total p
  have hy : pt q.2 + pt q.1 = den (total p) := by rw [add_comm, pt_total, h]
  have H := grid_exact w _ _ _ _ (pair_one p)
    (show pt q.2 / den (total p) + pt q.1 / den (total p) = 1 by rw [add_comm,h]; exact pair_one q)
  have hq : (pt q.2 / den (total p) - pt q.1 / den (total p))^2 = location q := by
    rw [h, sub_sq_comm]; rfl
  change onGrid (rowGrid w) (location p) _ = _ at H
  rw [hq] at H
  change average (cooked w) _ _ _ _ = _
  rw [H]
  simp only [average, cooked,
    show mid (pt p.1) (pt q.2) (pt q.1) (pt p.2) = den (total p) by unfold mid; linarith,
    show mid (pt p.2) (pt q.2) (pt q.1) (pt p.1) = den (total p) by unfold mid; linarith,
    show mid (pt p.1) (pt q.1) (pt q.2) (pt p.2) = den (total p) by unfold mid; linarith,
    show mid (pt p.2) (pt q.1) (pt q.2) (pt p.1) = den (total p) by unfold mid; linarith]
  ring

end Erdos749.Angular
