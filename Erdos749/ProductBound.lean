import Erdos749.ProductSquare

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Multiplicative

variable {F G : Finset ℕ} {C H L : ℕ}

/-!
A quantitative estimate retaining the height and moment parameters,
and a uniform specialization giving a factor 3/4 per digit.
-/

theorem power_bound (hu : ∀ x ∈ F, x ≤ H)
    (hc : ∀ n, ways F F n ≤ C) (q : ℕ) :
    (2*q+1)*(power F q)^2 ≤ (2*q+1+2*C*H)*H^(2*q) := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (show 0 < 4 by decide) q)
  calc
    _ = (2*q+1)*(4^q * (power F q)^2) := by ring
    _ ≤ (2*q+1)*((2*H)^(2*q) + C * ∑ n ∈ range (2*H), n^(2*q)) :=
      Nat.mul_le_mul_left _ (power_square hu hc q)
    _ = (2*q+1)*(2*H)^(2*q)+C*((2*q+1)*∑ n ∈ range (2*H), n^(2*q)) := by ring
    _ ≤ (2*q+1)*(2*H)^(2*q)+C*(2*H)^(2*q+1) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (power_range _ _)) _
    _ = _ := by
      rw [pow_succ,mul_pow,show 2^(2*q) = 4^q by rw [pow_mul]; rfl]
      ring

theorem power_save (hH : 2 ≤ H) (hu : ∀ x ∈ F, x ≤ H)
    (hc : ∀ n, ways F F n ≤ C) {q : ℕ} (hq : 4*C ≤ q) :
    4*(power F q)^2 ≤ 3*H^(2*q+1) := by
  have he : 4*(2*q+1+2*C*H) ≤ 3*(2*q+1)*H := by
    have := Nat.mul_le_mul_left (2*(2*q+1)) hH
    have := Nat.mul_le_mul_right H hq
    linarith
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*q+1 by omega)
  calc
    _ = 4*((2*q+1)*(power F q)^2) := by ring
    _ ≤ 4*((2*q+1+2*C*H)*H^(2*q)) := Nat.mul_le_mul_left _ (power_bound hu hc q)
    _ ≤ 3*(2*q+1)*H*H^(2*q) := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ he
    _ = _ := by rw [pow_succ]; ring

end Erdos749.Multiplicative
