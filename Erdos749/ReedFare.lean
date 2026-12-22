import Erdos749.ReedRate

/-! No dependence on the width of the previous low residue ring. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

namespace Scale
open Real

variable {u g h w a b q s t : ℕ}

namespace Plan
variable (R : Plan u g h w a b q)
include R

lemma test (hs : s + 1 ≤ u) (ht : t + 1 ≤ u) :
    (↑(q^(s*t+1)) : ℝ) * exp (-tilt g u) ≤ 1 / 8 := by
  apply security (m:=h*(s*t+1)) (by rw [R.card,pow_mul])
  have hs' : s * t + 1 ≤ u^2 := by
    have := Nat.mul_le_mul hs ht
    nlinarith
  have hh : h ≤ 15 * g := by have := R.tall; have := R.high; omega
  have hg : 1 ≤ g * u^2 :=
    one_le_mul_of_one_le_of_one_le R.tall (one_le_pow₀ R.one)
  have he : h * (s*t+1) + 4 ≤ 32 * g * u^2 := by
    nlinarith [Nat.mul_le_mul hh hs']
  rw [tilt]
  exact_mod_cast he

lemma catchment :
    (↑(a*a) : ℝ) * exp (-(↑((q - 3) / 2) * rate g u ^ 2)) / error u ≤ 1 / 8 := by
  have hl : (↑((q - 3) / 2) : ℝ) * rate g u ^ 2 ≥ 16 * (u : ℝ)^2 := by
    have hh := Nat.cast_le (α:=ℝ) |>.mpr R.lower
    push_cast at hh
    rw [rate,div_pow,← mul_div_assoc,ge_iff_le,le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (u:ℝ))]
  have hs : (↑(u+u+u : ℕ) : ℝ) + 4 ≤ 16 * (u : ℝ)^2 := by
    have hu : (1:ℝ) ≤ u := by exact_mod_cast R.one
    push_cast
    nlinarith
  have ha : a*a*2^u ≤ 2^(u+u+u) := by
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul R.left R.left)
  refine le_trans (le_of_eq ?_) (security ha (hs.trans hl))
  unfold error
  rw [one_div, div_inv_eq_mul, Nat.cast_mul _ (2^u), Nat.cast_pow, Nat.cast_ofNat]
  ring

lemma money (hs : s + 1 ≤ u) (ht : t + 1 ≤ u) :
    allowance a (q^(s*t+1)) (q^(s*s+1)) q (tilt g u) (rate g u) (error u) < 1 := by
  unfold allowance
  linarith [R.test hs ht,R.test hs hs,R.catchment]

end Plan

lemma error_pos (u : ℕ) : 0 < error u := by unfold error; positivity

theorem budget (K : Type*) [Fintype K] (hq : Fintype.card K = 2^h)
    (hu : 1 ≤ u) (hh : 256 * u ≤ h) (hw : w + w ≤ h)
    (hs : s + 1 ≤ u) (ht : t + 1 ≤ u) (ha : a ≤ 2^u) (hb : b ≤ 2^u) :
    Budget K s t a b w (error u) (size (h/8) u) (forks u) := by
  have R : Plan u (h/8) h w a b (Fintype.card K) :=
    ⟨hu, by omega, by omega, by omega, hw,ha,hb,hq⟩
  exact ⟨_,_,_,R.finance,R.money hs ht⟩

end Scale

end Erdos749.Reed
