import Erdos749.ReedBoards
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
A numerical schedule for two compressed boards. A panel of dimension h
costs O((h + 4^u) u²), where u controls both logarithmic list length
and precision. The fork budget is independent of h.
-/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

namespace Scale
open Real Draw

variable {u g h w a b q s t : ℕ}

def size (g u : ℕ) := 262144 * (g + 4^u) * u^2
def forks (u : ℕ) := 33 * u^2
def tilt (g u : ℕ) : ℝ := 32 * g * (u : ℝ)^2
def rate (g u : ℕ) : ℝ := 8 * u / 2^(4*g)
def error (u : ℕ) : ℝ := 1 / 2^u

structure Plan (u g h w a b q : ℕ) : Prop where
  one : 1 ≤ u
  start : 32 * u ≤ g
  low : 8 * g ≤ h
  high : h ≤ 8 * g + 7
  half : w + w ≤ h
  left : a ≤ 2^u
  right : b ≤ 2^u
  card : q = 2^h

namespace Plan

variable (R : Plan u g h w a b q)
include R

lemma tall : 1 ≤ g := by have := R.one; have := R.start; omega

lemma upper : q - 1 ≤ 128 * (2^(4*g))^2 := by
  calc
    _ ≤ q := Nat.sub_le _ _
    _ ≤ 2^(8*g+7) := R.card.le.trans (Nat.pow_le_pow_right (by decide) R.high)
    _ = _ := by rw [pow_add,← pow_mul,show 4*g*2 = 8*g by omega]; ring

lemma lower : (2^(4*g))^2 ≤ 4 * ((q - 3) / 2) := by
  have hh : (2^(4*g))^2 ≤ q := by
    rw [← pow_mul,R.card,show 4*g*2 = 8*g by omega]
    exact Nat.pow_le_pow_right (by decide) R.low
  have hi : 16 ≤ q := by
    rw [R.card]
    exact Nat.pow_le_pow_right (n:=2) (i:=4) (by decide) (by
      have := R.tall; have := R.low; omega)
  omega

lemma small : a * (b * 2^w) ≤ 4^u * (8 * 2^(4*g)) := by
  have hw : w ≤ 4*g+3 := by have := R.half; have := R.high; omega
  have hb : 2^w ≤ 8 * 2^(4*g) := by
    rw [mul_comm,show (8:ℕ) = 2^3 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) hw
  rw [← mul_assoc,show (4:ℕ)^u = 2^u * 2^u by rw [← mul_pow]; norm_num]
  exact Nat.mul_le_mul (Nat.mul_le_mul R.left R.right) hb

lemma double : a * (q - 1) * (2*a) ≤ 256 * 4^u * (2^(4*g))^2 := by
  refine (Nat.mul_le_mul (Nat.mul_le_mul R.left R.upper)
    (Nat.mul_le_mul_left 2 R.left)).trans ?_
  rw [show (4:ℕ)^u = 2^u * 2^u by rw [← mul_pow]; norm_num]
  exact le_of_eq (by ring)

lemma triple : 4^g * (a * (q - 1) * (2*a * (2*a))) * (8*u)^3 ≤ (2^(4*g))^3 := by
  have hy : 4^g * 2^u * 128 * (2 * 2^u * (2 * 2^u)) * (8 * 2^u)^3 ≤ 2^(4*g) := by
    have he : 4^g * 2^u * 128 * (2 * 2^u * (2 * 2^u)) * (8 * 2^u)^3 =
        (2:ℕ)^(2*g+6*u+18) := by
      rw [pow_add, pow_add, pow_mul 2 2 g, mul_comm 6 u, pow_mul 2 u 6]
      ring
    rw [he]
    exact Nat.pow_le_pow_right (by decide) (by have := R.start; have := R.one; omega)
  calc
    _ ≤ 4^g * (2^u * (128 * (2^(4*g))^2) * (2*2^u * (2*2^u))) * (8 * 2^u)^3 := by
      have ha := R.left
      have hq := R.upper
      have hu : u ≤ 2^u := Nat.lt_two_pow_self.le
      gcongr
    _ = (4^g * 2^u * 128 * (2 * 2^u * (2 * 2^u)) * (8 * 2^u)^3) * (2^(4*g))^2 := by ring
    _ ≤ 2^(4*g) * (2^(4*g))^2 := Nat.mul_le_mul_right _ hy
    _ = _ := by ring

lemma paid : 8 * u ≤ 2^(4*g) := by
  calc
    _ ≤ 8 * 2^u := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ = 2^(3+u) := by rw [pow_add]; norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by have := R.start; have := R.one; omega)

lemma good : rate g u ≤ 1 := by
  rw [rate,div_le_one (by positivity)]
  exact_mod_cast R.paid

end Plan
end Scale

end Erdos749.Reed
