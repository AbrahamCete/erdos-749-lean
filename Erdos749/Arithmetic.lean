import Erdos749.Kernel

open Finset MeasureTheory Real
open scoped Classical
noncomputable section
namespace Erdos749.Angular

/-!
Integer coefficient arithmetic for the angular certificates. Rows are in
ascending order. Nothing numerical is trusted: the identities below
interpret the lists over ℝ, including at the kernel verification stage.
-/

abbrev P := List ℤ
abbrev Grid := List P

def val : P → ℝ → ℝ
  | [], _ => 0
  | a::p, x => a + x * val p x

def onGrid : Grid → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | a::p, x, y => val a y + x * onGrid p x y

def plus : P → P → P
  | [], q => q
  | a::p, [] => a::p
  | a::p, b::q => (a+b)::plus p q

def times (a : ℤ) (p : P) := p.map (fun b => a*b)

def mulP : P → P → P
  | [], _ => []
  | a::p, q => plus (times a q) (0::mulP p q)

def plusG : Grid → Grid → Grid
  | [], q => q
  | a::p, [] => a::p
  | a::p, b::q => plus a b :: plusG p q

def timesG (a : ℤ) (p : Grid) := p.map (times a)

def tensor (p q : P) := p.map (fun a => times a q)

def along : Grid → P
  | [] => []
  | p::g => plus p (0::along g)

@[simp] lemma val_plus (p q : P) (x : ℝ) :
    val (plus p q) x = val p x + val q x := by
  induction p generalizing q with
  | nil => simp [plus, val]
  | cons a p ih => cases q <;> simp [plus, val, ih]; ring

@[simp] lemma val_times (a : ℤ) (p : P) (x : ℝ) :
    val (times a p) x = a * val p x := by
  induction p with
  | nil => simp [times, val]
  | cons b p ih =>
    change val (a*b :: times a p) x = _
    rw [val, val, ih, Int.cast_mul]
    ring

@[simp] lemma val_mul (p q : P) (x : ℝ) :
    val (mulP p q) x = val p x * val q x := by
  induction p with
  | nil => simp [mulP, val]
  | cons a p ih => rw [mulP, val_plus, val_times, val, val, ih]; push_cast; ring

@[simp] lemma grid_plus (p q : Grid) (x y : ℝ) :
    onGrid (plusG p q) x y = onGrid p x y + onGrid q x y := by
  induction p generalizing q with
  | nil => simp [plusG, onGrid]
  | cons a p ih => cases q <;> simp [plusG, onGrid, ih]; ring

@[simp] lemma grid_times (a : ℤ) (p : Grid) (x y : ℝ) :
    onGrid (timesG a p) x y = a * onGrid p x y := by
  induction p with
  | nil => simp [timesG, onGrid]
  | cons b p ih =>
    change onGrid (times a b :: timesG a p) x y = _
    rw [onGrid, onGrid, ih, val_times]; ring

@[simp] lemma grid_tensor (p q : P) (x y : ℝ) :
    onGrid (tensor p q) x y = val p x * val q y := by
  induction p with
  | nil => simp [tensor, val, onGrid]
  | cons a p ih =>
    change onGrid (times a q :: tensor p q) x y = _
    rw [onGrid, val, val_times, ih]; ring

@[simp] lemma val_along (p : Grid) (x : ℝ) :
    val (along p) x = onGrid p x x := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [along, val, onGrid, ih]

variable {α : Type}

def sumP (l : List α) (f : α → P) := l.foldr (fun a p => plus (f a) p) []
def sumG (l : List α) (f : α → Grid) := l.foldr (fun a p => plusG (f a) p) []

def agg (l : List α) (f : α → ℝ) := (l.map f).sum

@[simp] theorem agg_nil (f : α → ℝ) : agg [] f = 0 := rfl
@[simp] theorem agg_cons (a : α) (l : List α) (f : α → ℝ) :
    agg (a::l) f = f a + agg l f := by simp [agg]

theorem agg_add (l : List α) (f g : α → ℝ) :
    agg l (fun a => f a + g a) = agg l f + agg l g := List.sum_map_add

theorem agg_mul (l : List α) (f : α → ℝ) (r : ℝ) :
    agg l (fun a => f a * r) = agg l f * r := List.sum_map_mul_right l f r

theorem mul_agg (l : List α) (r : ℝ) (f : α → ℝ) :
    agg l (fun a => r * f a) = r * agg l f := List.sum_map_mul_left l f r

theorem agg_mono (l : List α) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : agg l f ≤ agg l g := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => rw [agg_cons, agg_cons]; exact add_le_add (h a) ih

@[simp] theorem val_sum (l : List α) (f : α → P) (x : ℝ) :
    val (sumP l f) x = agg l (fun a => val (f a) x) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [show sumP (a::l) f = plus (f a) (sumP l f) by rfl, val_plus, ih, agg_cons]

@[simp] theorem grid_sum (l : List α) (f : α → Grid) (x y : ℝ) :
    onGrid (sumG l f) x y = agg l (fun a => onGrid (f a) x y) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [show sumG (a::l) f = plusG (f a) (sumG l f) by rfl, grid_plus, ih, agg_cons]

lemma val_cont (p : P) : Continuous (val p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih =>
    exact continuous_const.add (continuous_id.mul ih)

lemma grid_cont (p : Grid) : Continuous (fun z : ℝ × ℝ => onGrid p z.1 z.2) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih =>
    exact ((val_cont a).comp continuous_snd).add (continuous_fst.mul ih)

end Erdos749.Angular
