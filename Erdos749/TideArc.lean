import Erdos749.TidePlancherel

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise ComplexConjugate
noncomputable section
namespace Erdos749.Tide

variable {a b d i j k l m n N M P D L T K C : ℕ} {A : Set ℕ} {c u v : ℝ}
variable [NeZero P]

/-- Unsigned frequency, in integer bins. -/
def freq (k : ZMod P) : ℕ := min k.val (-k).val

@[simp] lemma unit (k : ZMod P) : ‖ZMod.stdAddChar k‖ = 1 :=
  Circle.norm_coe _

lemma arc_nonneg {k : ZMod P} (hk : 2*k.val ≤ P) :
    (k.val : ℝ) / P ≤ ‖ZMod.stdAddChar k - 1‖ ∧
    ‖ZMod.stdAddChar k - 1‖ ≤ 8*k.val / P := by
  have hp : (0 : ℝ) < P := by exact_mod_cast NeZero.pos _
  have hx : (2 : ℝ)*k.val ≤ P := by exact_mod_cast hk
  let r : ℝ := π * k.val / P
  have hr : 0 ≤ r := by unfold r; positivity
  have hs : r ≤ π/2 := by
    rw [show r = π * k.val / P from rfl, div_le_div_iff₀ hp (by norm_num : (0 : ℝ) < 2)]
    nlinarith [mul_le_mul_of_nonneg_left hx pi_pos.le]
  have he : ZMod.stdAddChar k = Complex.exp (Complex.I * ((2*r : ℝ) : ℂ)) := by
    have e := ZMod.stdAddChar_coe (N := P) (k.val : ℤ)
    push_cast at e
    rw [ZMod.natCast_zmod_val] at e
    rw [e]
    congr 1
    unfold r
    push_cast
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2*r/2 = r by ring, abs_of_nonneg (mul_nonneg (by norm_num)
      (sin_nonneg_of_nonneg_of_le_pi hr (hs.trans (half_le_self pi_pos.le))))]
  constructor
  · have hh : 2 / π * r = 2 * k.val / P := by
      unfold r
      field_simp
    have hb := mul_le_sin hr hs
    rw [hh, mul_div_assoc] at hb
    linarith [show (0 : ℝ) ≤ k.val / P by positivity]
  · have hh : 2*r ≤ 8*k.val / P := by
      unfold r
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hp.le
      nlinarith [mul_le_mul_of_nonneg_right pi_le_four (Nat.cast_nonneg (α:=ℝ) k.val)]
    linarith [Real.sin_le hr]

lemma arc (k : ZMod P) :
    (freq k : ℝ) / P ≤ ‖ZMod.stdAddChar (-k) - 1‖ ∧
    ‖ZMod.stdAddChar (-k) - 1‖ ≤ 8*freq k / P := by
  by_cases hv : k = 0
  · simp [hv, freq]
  let _ : NeZero k := ⟨hv⟩
  have hh : k.val + (-k).val = P := by
    rw [ZMod.val_neg_of_ne_zero]
    have := ZMod.val_lt k
    omega
  rcases le_total k.val (-k).val with h | h
  · have he := arc_nonneg (k:=k) (by omega)
    rw [freq, min_eq_left h, AddChar.map_neg_eq_conj,
      show conj (ZMod.stdAddChar k) - 1 = conj (ZMod.stdAddChar k - 1) by simp,
      Complex.norm_conj]
    exact he
  · rw [freq, min_eq_right h]
    exact arc_nonneg (by omega)

end Erdos749.Tide
