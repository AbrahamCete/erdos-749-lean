import Erdos749.Arithmetic

open Finset MeasureTheory Real
open scoped Classical
noncomputable section
namespace Erdos749.Angular

/-!
Bernstein certificates on x = s/(1+s), s ≥ 0. Coefficient signs of
(1+s)^m p(s/(1+s)) prove a bound throughout the real interval.
-/

def many : ℕ → P
  | 0 => [1]
  | n+1 => mulP [1,1] (many n)

def raiseP : ℕ → P → P
  | _, [] => []
  | 0, a::_ => [a]
  | m+1, a::p => plus (times a (many (m+1))) (0 :: raiseP m p)

def raiseG : ℕ → Grid → Grid
  | _, [] => []
  | 0, a::_ => [a]
  | m+1, a::p => plusG (tensor (many (m+1)) a) ([] :: raiseG m p)

def raised (m : ℕ) (g : Grid) := raiseG m (g.map (raiseP m))

def okP (m : ℕ) (p : P) : Bool :=
  decide (p.length ≤ m+1) && (raiseP m p).all (fun a => decide (0 ≤ a))

def okG (m : ℕ) (g : Grid) : Bool :=
  decide (g.length ≤ m+1) && g.all (fun a => decide (a.length ≤ m+1)) &&
  (raised m g).all (fun p => p.all (fun a => decide (0 ≤ a)))

theorem val_many (m : ℕ) (s : ℝ) : val (many m) s = (1+s)^m := by
  induction m with
  | zero => simp [many, val]
  | succ m ih => rw [many, val_mul, ih, pow_succ']; simp [val]

lemma val_raise (m : ℕ) (p : P) {s : ℝ} (hs : 0 ≤ s) (hp : p.length ≤ m+1) :
    val (raiseP m p) s = (1+s)^m * val p (s/(1+s)) := by
  induction m generalizing p with
  | zero =>
    cases p with
    | nil => simp [raiseP, val]
    | cons a p =>
      have he : p = [] := by simpa using hp
      simp [he, raiseP, val]
  | succ m ih =>
    cases p with
    | nil => simp [raiseP, val]
    | cons a p =>
      have hh : p.length ≤ m+1 := by simpa using hp
      rw [raiseP, val_plus, val_times, val_many, val, val, ih _ hh, pow_succ]
      push_cast
      field_simp
      ring

lemma grid_raise (m : ℕ) (p : Grid) {s : ℝ} (hs : 0 ≤ s) (hp : p.length ≤ m+1) (t : ℝ) :
    onGrid (raiseG m p) s t = (1+s)^m * onGrid p (s/(1+s)) t := by
  induction m generalizing p with
  | zero =>
    cases p with
    | nil => simp [raiseG, onGrid]
    | cons a p =>
      have he : p = [] := by simpa using hp
      simp [he, raiseG, onGrid]
  | succ m ih =>
    cases p with
    | nil => simp [raiseG, onGrid]
    | cons a p =>
      have hh : p.length ≤ m+1 := by simpa using hp
      rw [raiseG, grid_plus, grid_tensor, val_many, onGrid, onGrid, ih _ hh, pow_succ, val]
      field_simp
      ring

lemma grid_map (m : ℕ) (p : Grid) {t : ℝ} (ht : 0 ≤ t) (hp : ∀ a ∈ p, a.length ≤ m+1)
    (s : ℝ) : onGrid (p.map (raiseP m)) s t = (1+t)^m * onGrid p s (t/(1+t)) := by
  induction p with
  | nil => simp [onGrid]
  | cons a p ih =>
    rw [List.map_cons, onGrid, onGrid, val_raise _ _ ht (hp a (by simp)),
      ih (fun b hb => hp b (by simp [hb]))]
    ring

lemma val_nn (p : P) {s : ℝ} (hs : 0 ≤ s) (hp : ∀ a ∈ p, 0 ≤ a) : 0 ≤ val p s := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    rw [val]
    exact add_nonneg (by exact_mod_cast hp a (by simp))
      (mul_nonneg hs (ih fun b hb => hp b (by simp [hb])))

lemma grid_nn (p : Grid) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hp : ∀ a ∈ p, ∀ b ∈ a, 0 ≤ b) : 0 ≤ onGrid p s t := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    rw [onGrid]
    exact add_nonneg (val_nn _ ht (hp a (by simp)))
      (mul_nonneg hs (ih fun b hb => hp b (by simp [hb])))

lemma param {x : ℝ} (hx : x ∈ Set.Ico (0:ℝ) 1) : ∃ t : ℝ, 0 ≤ t ∧ x = t/(1+t) := by
  obtain ⟨hl,hu⟩ := hx
  refine ⟨x/(1-x), div_nonneg hl (by linarith),?_⟩
  rw [eq_div_iff (by have : 0 ≤ x/(1-x) := div_nonneg hl (by linarith); linarith)]
  field_simp
  ring

theorem okP_sound {m : ℕ} {p : P} (h : okP m p = true)
    {x : ℝ} (hx : x ∈ Set.Ico (0:ℝ) 1) : 0 ≤ val p x := by
  simp only [okP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨s,hs,rfl⟩ := param hx
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < (1+s)^m by positivity)
  rw [← val_raise m p hs h.1]
  exact val_nn _ hs h.2

theorem okG_sound {m : ℕ} {g : Grid} (h : okG m g = true)
    {x y : ℝ} (hx : x ∈ Set.Ico (0:ℝ) 1) (hy : y ∈ Set.Ico (0:ℝ) 1) :
    0 ≤ onGrid g x y := by
  simp only [okG, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨s,hs,rfl⟩ := param hx
  obtain ⟨t,ht,rfl⟩ := param hy
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < (1+t)^m by positivity)
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < (1+s)^m by positivity)
  rw [← grid_map m g ht h.1.2, ← grid_raise m _ hs (by simpa using h.1.1)]
  exact grid_nn _ hs ht h.2

end Erdos749.Angular
