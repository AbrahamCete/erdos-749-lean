import Erdos749.FlagAlarm

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Flag

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {p q t L : ℕ} {V : Finset ℕ}

/-! The growth trigger approaches X^((1−3^(-k))/2) from above. -/

lemma ratio (k m : ℕ) :
    (2 * 3^k * 3^m) * depth k m ≤ (3^k - 1) * (3^m+1) * span k m := by
  let a := alphabetExp m
  let b := radixExp m
  have hh : a+b ≤ 3*a := by unfold a b alphabetExp radixExp; omega
  have ht := Nat.pow_le_pow_left hh k
  rw [mul_pow] at ht
  have hu : 3^k * saving a b k ≤ (3^k-1)*(a+b)^k := by
    have hc : 1 ≤ 3^k := Nat.one_le_pow _ _ (by decide)
    have he := saving_add a b k
    rw [Nat.sub_mul,one_mul]
    exact Nat.le_sub_of_add_le (by nlinarith only [ht,congrArg (3^k * ·) he])
  calc
    _ = (3^k * saving a b k) * (a*b) := by
      change 2*3^k*3^m*(a*saving a b k) = _
      unfold b radixExp
      ring
    _ ≤ ((3^k-1)*(a+b)^k) * (a*b) := Nat.mul_le_mul_right _ hu
    _ = _ := by
      change _ = (3^k-1)*a*(b*(a+b)^k)
      ring

lemma tune (h : q*(3^k-1) < p*(2*3^k)) :
    ∃ m : ℕ, q*depth k m < p*span k m := by
  let m := q*(3^k-1)
  have he : m < 3^m :=
    (Nat.lt_two_pow_self (n := m)).trans_le (Nat.pow_le_pow_left (by decide) _)
  have ht : q*(3^k-1)*(3^m+1) < p*(2*3^k)*3^m := by
    have hh := Nat.mul_le_mul_right (3^m) (show m+1 ≤ p*(2*3^k) from h)
    change m*(3^m+1) < _
    nlinarith only [he,hh]
  refine ⟨m,lt_of_mul_lt_mul_left' (a := 2*3^k*3^m) ?_⟩
  have hu : 0 < span k m := by unfold span extent radixExp alphabetExp; positivity
  calc
    _ = q * ((2*3^k*3^m)*depth k m) := by ring
    _ ≤ q * ((3^k-1)*(3^m+1)*span k m) := Nat.mul_le_mul_left _ (ratio k m)
    _ = q*(3^k-1)*(3^m+1)*span k m := by ring
    _ < p*(2*3^k)*3^m*span k m := Nat.mul_lt_mul_of_pos_right ht hu
    _ = _ := by ring

end Erdos749.Trap.Flag
