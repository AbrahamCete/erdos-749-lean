import Erdos749.ShearGrowth

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Split

/-! The two cuts k² ≥ (1+r)l² and k² ≥ (1+r/2)l²
saturate different triple-deletion budgets. -/

private theorem root :
    ∃ r : ℝ, r ∈ Set.Icc (26321986/100000000) (26321987/100000000) ∧
      2*r^3+r^2-8*r+2 = 0 := by
  let f (z : ℝ) := 2*z^3+z^2-8*z+2
  exact intermediate_value_Icc' (f := f) (by norm_num)
    (by unfold f; fun_prop) (by norm_num [Set.mem_Icc,f])

def r := root.choose
def b := 2*r+r^2/2
def h := 1-b
def e := h/(2+r)
def c := e+r

lemma r_bound : 26321986/100000000 ≤ r ∧ r ≤ 26321987/100000000 :=
  root.choose_spec.1

lemma r_window : 26/100 < r ∧ r < 27/100 := by
  constructor <;> linarith [r_bound]

lemma b_window : 56/100 < b ∧ b < 57/100 := by
  unfold b
  constructor <;> nlinarith [r_bound]

lemma h_window : 43/100 < h ∧ h < 44/100 := by
  unfold h
  constructor <;> linarith [b_window]

lemma e_eq : (2+r)*e = h := mul_div_cancel₀ _ (by linarith [r_window])

lemma e_window : 18/100 < e ∧ e < 20/100 := by
  have hp : 0 < 2+r := by linarith [r_window]
  rw [e,lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith [r_window,h_window]

lemma c_eq : c*(5+2*r) = 2*(1+r) := by
  have he : 2*r^3+r^2-8*r+2 = 0 := root.choose_spec.2
  apply mul_left_cancel₀ (by linarith [r_window] : 2+r ≠ 0)
  have he' := e_eq
  unfold h b at he'
  unfold c
  linear_combination (5+2*r)*he' + he/2

theorem c_lower : 45715503/100000000 < c := by
  apply lt_of_mul_lt_mul_right _ (by linarith [r_bound] : 0 ≤ 5+2*r)
  rw [c_eq]
  linarith [r_bound]

lemma c_lt : c < 1/2 := by unfold c; linarith [e_window,r_window]

lemma shift_primary : (2-2*c)*(1+r) = 3*c := by linarith only [c_eq]
lemma shift_aux : (2-2*r)*(1+r/2) = 3*r+2*h := by unfold h b; ring

abbrev start := 16384

def bits (t : ℝ) (k : ℕ) := ⌊t*(k:ℝ)^2⌋₊ - 64*k
def budget (k : ℕ) := bits e k + bits r k

structure Rate (s t : ℝ) : Prop where
  low : 18/100 < t
  high : t < 27/100
  margin : 2*t ≤ s
  cap : s ≤ 1

lemma primary : Rate h e :=
  ⟨e_window.1,by linarith [e_window],by linarith [e_window,h_window],by linarith [h_window]⟩
lemma aux : Rate b r :=
  ⟨by linarith [r_window],r_window.2,by linarith [r_window,b_window],by linarith [b_window]⟩

end Erdos749.Split
