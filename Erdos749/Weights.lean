import Erdos749.Bernstein

open Finset MeasureTheory Real
open scoped Classical
noncomputable section
namespace Erdos749.Angular

/-!
Reversing the orientation of a representation removes the odd powers
of its imbalance. The factors 2 in the monomial arguments ensure that
all resulting coefficients are integers.
-/

def halves : ℕ → P × P
  | 0 => ([1],[])
  | n+1 =>
    let r := halves n
    (plus r.1 (0 :: r.2), plus r.1 r.2)

def sym : ℕ → ℕ → P
  | 0, j => (halves j).1
  | i+1, 0 => (halves (i+1)).1
  | i+1, j+1 => mulP [1,-1] (sym i j)

theorem val_halves (n : ℕ) (t : ℝ) :
    val (halves n).1 (t^2) = ((1+t)^n + (1-t)^n)/2 ∧
    t * val (halves n).2 (t^2) = ((1+t)^n - (1-t)^n)/2 := by
  induction n with
  | zero => norm_num [halves, val]
  | succ n ih =>
    simp only [halves, val_plus, val, Int.cast_zero, zero_add, pow_succ (1+t), pow_succ (1-t)]
    constructor
    · linarith only [ih.1, congrArg (fun z => t*z) ih.2]
    · linarith only [congrArg (fun z => t*z) ih.1, ih.2]

theorem val_sym (i j : ℕ) (x y : ℝ) (h : x+y = 1) :
    val (sym i j) ((x-y)^2) = ((2*x)^i * (2*y)^j + (2*y)^i * (2*x)^j)/2 := by
  have he (n : ℕ) : val (halves n).1 ((x-y)^2) = ((2*x)^n + (2*y)^n)/2 := by
    rw [(val_halves n _).1, show 1+(x-y) = 2*x by linarith, show 1-(x-y) = 2*y by linarith]
  induction i generalizing j with
  | zero => simp [sym, he, add_comm]
  | succ i ih =>
    cases j with
    | zero => simp [sym, he]
    | succ j =>
      have hh : val [1,-1] ((x-y)^2) = 4*x*y := by
        simp [val]; nlinarith [congrArg (fun z => z^2) h]
      rw [sym, val_mul, hh, ih, pow_succ, pow_succ, pow_succ, pow_succ]
      ring

abbrev Term := ℕ × ℕ × ℤ
abbrev Row := List Term

def deg (a : Term) := a.1 + a.2.1
def coef (a b : Term) := a.2.2 * b.2.2 * ((deg a + deg b).factorial : ℤ)
def rowGrid (w : Row) : Grid :=
  sumG w fun a => sumG w fun b =>
    timesG (coef a b) (tensor (sym a.1 b.2.1) (sym a.2.1 b.1))

def rowDiag (w : Row) : P :=
  sumP w fun a => sumP w fun b => times (coef a b) (sym (deg a) (deg b))

def oddProd : ℕ → ℤ
  | 0 => 1
  | i+1 => (2*(i:ℤ)+1)*oddProd i

def rowMean (w : Row) : ℤ := (w.map fun a => a.2.2 * oddProd (deg a)).sum

def powers (a : Term) (x y : ℝ) := (2*x)^a.1 * (2*y)^a.2.1
def monomial (a : Term) (x y : ℝ) := a.2.2 * powers a x y
def wt (w : Row) (x y : ℝ) := agg w fun a => monomial a x y

def form (w : Row) (x y u v : ℝ) :=
  agg w fun a => agg w fun b => (coef a b : ℝ) * (powers a x y * powers b u v)

lemma form_cont (w : Row) {α : Type} [TopologicalSpace α] {x y u v : α → ℝ}
    (hx : Continuous x) (hy : Continuous y) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun t => form w (x t) (y t) (u t) (v t)) := by
  have h {β : Type} (l : List β) (f : β → α → ℝ) (hf : ∀ a, Continuous (f a)) :
      Continuous (fun t => agg l fun a => f a t) := by
    induction l with
    | nil => exact continuous_const
    | cons a l ih => simp only [agg_cons]; exact (hf a).add ih
  apply h
  intro a
  apply h
  intro b
  unfold powers
  fun_prop

theorem grid_exact (w : Row) (x y u v : ℝ) (h : x+v = 1) (h' : y+u = 1) :
    onGrid (rowGrid w) ((x-v)^2) ((y-u)^2) = average (form w) x y u v := by
  apply mul_right_cancel₀ (show (4:ℝ) ≠ 0 by norm_num)
  rw [average, div_mul_cancel₀ _ (by norm_num)]
  simp only [rowGrid, grid_sum, grid_times, grid_tensor, val_sym _ _ _ _ h, val_sym _ _ _ _ h',
    form, ← agg_add, ← agg_mul]
  refine congrArg (agg w) (funext fun a => congrArg (agg w) (funext fun b => ?_))
  unfold powers
  ring

theorem diag_exact (w : Row) (x y : ℝ) (h : x+y = 1) :
    val (rowDiag w) ((x-y)^2) = (form w x x y y + form w y y x x)/2 := by
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
  simp only [rowDiag, val_sum, val_times, val_sym _ _ _ _ h, form, ← agg_add, ← agg_mul]
  refine congrArg (agg w) (funext fun a => congrArg (agg w) (funext fun b => ?_))
  simp only [powers, deg, pow_add]
  ring

end Erdos749.Angular
