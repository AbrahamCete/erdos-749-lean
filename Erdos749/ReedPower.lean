import Erdos749.ReedBulk

/-! The two-scale switch can use strictly sublinear powers of the old
bit width for both ordered peaks and mixed peaks. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

namespace Power

def labels (j : ℕ) := 61*j
def width (j : ℕ) := labels j + labels j
def precision (j : ℕ) := width j + 1
def peak (j : ℕ) := 2^(999*j)

variable {j h d s t u v a b : ℕ}

lemma mul (ha : a ≤ 2^s) (hb : b ≤ 2^t) (hp : s+t ≤ u) : a*b ≤ 2^u := by
  refine (Nat.mul_le_mul ha hb).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) hp

lemma add (ha : a ≤ 2^s) (hb : b ≤ 2^s) (hp : s+1 ≤ u) : a+b ≤ 2^u := by
  refine (Nat.add_le_add ha hb).trans ?_
  rw [← mul_two,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) hp

lemma relax (ha : a ≤ 2^s) (hs : s ≤ t) : a ≤ 2^t :=
  ha.trans (Nat.pow_le_pow_right (by decide) hs)

lemma widen (j : ℕ) : precision j ≤ 2^(j+7) := by
  rw [precision,width,labels,pow_add]
  have := Nat.lt_two_pow_self (n:=j)
  omega

lemma many (j : ℕ) : #(tags (width j)) ≤ 2^(122*j) := by
  rw [card_tags,show width j = 122*j by unfold width labels; omega]
  exact Nat.sub_le ..

lemma cheap (j : ℕ) : 4^precision j ≤ 2^(244*j+2) := by
  rw [show 4 = 2^2 by decide,← pow_mul,show 2*precision j = 244*j+2 by
    unfold precision width labels; omega]

lemma size (hj : 1024 ≤ j) (hh : h ≤ 2^(507*j)) :
    Scale.size (h/8) (precision j) ≤ 2^(509*j+33) := by
  unfold Scale.size
  rw [sq]
  have h₁ := add ((Nat.div_le_self h 8).trans hh)
    (relax (cheap j) (show 244*j+2 ≤ 507*j by omega)) le_rfl
  have h₂ := mul (show 262144 ≤ 2^18 by decide) h₁ le_rfl
  exact mul h₂ (mul (widen j) (widen j) le_rfl) (by omega)

lemma forks (j : ℕ) :
    Scale.forks (precision j)*3*(2*#(tags (width j))) ≤ 2^(124*j+23) := by
  unfold Scale.forks
  rw [sq]
  have h₁ := mul (show 33 ≤ 2^6 by decide) (mul (widen j) (widen j) le_rfl) le_rfl
  exact mul (mul h₁ (show 3 ≤ 2^2 by decide) le_rfl)
    (mul (show 2 ≤ 2^1 by decide) (many j) le_rfl) (by omega)

lemma self (hj : 1024 ≤ j) (hh : h ≤ 2^(507*j)) :
    2^(488*j+1) * costSelf h (precision j) (width j) ≤ peak j := by
  unfold costSelf edgePrice peak
  have h₁ := add (size hj hh) (relax (forks j) (by omega)) le_rfl
  have h₂ := mul (show 2 ≤ 2^1 by decide) h₁ le_rfl
  have h₃ := add h₂ (mul (show 2 ≤ 2^1 by decide) (many j) (by omega)) le_rfl
  exact mul le_rfl h₃ (by omega)

lemma mix (hj : 1024 ≤ j) (hh : h ≤ 2^(507*j)) :
    2^(488*j+1) * toll h (precision j) (width j) (width j) ≤ peak j := by
  unfold toll peak
  have h₁ := mul (many j) (many j) le_rfl
  have h₂ := mul h₁ (le_rfl : 2^(width j+3) ≤ 2^(width j+3)) le_rfl
  have h₃ := add (size hj hh) (mul (many j) h₂ (by unfold width labels; omega)) le_rfl
  exact mul le_rfl h₃ (by omega)

lemma listed (hj : 1024 ≤ j) :
    #(tags (width j)) * (#(tags (width j)) * 2^(488*j+1)) ≤ peak j :=
  mul (many j) (mul (many j) le_rfl le_rfl) (by omega)

end Power

end Erdos749.Reed
