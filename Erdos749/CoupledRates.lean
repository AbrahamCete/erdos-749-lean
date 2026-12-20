import Erdos749.CoupledGrowth

open Finset Real Filter AdditiveCombinatorics Erdos749.Tagged
open scoped Classical
noncomputable section
namespace Erdos749.Coupled

/-! Explicit rational slopes. Multiplying them all by a common
integer m absorbs the five packing bits, the extra translation bit,
the prime supply loss, and the two deletion allowances. -/

def x (g : ℕ) := 12*g+1
def y (g : ℕ) := 2*x g+6
def z (g : ℕ) := 2*x g+15
def headBits (g : ℕ) := x g*y g*z g
def tailBits (g : ℕ) := 6*y g*z g
def major (g : ℕ) := (x g)^2*z g
def minor (g : ℕ) := 6*(x g+6)*y g

variable {g m : ℕ}

lemma head_room (g : ℕ) : 2*major g < headBits g := by
  unfold major headBits z y x
  nlinarith [Nat.zero_le (g^2)]

lemma head_balance (g : ℕ) :
    major g * (2*headBits g+tailBits g) = (headBits g)^2 := by
  unfold major headBits tailBits y
  ring

lemma tail_room (g : ℕ) : 2*minor g+1 < tailBits g := by
  unfold minor tailBits z y x
  linarith [Nat.zero_le g]

lemma tail_price (hg : 2 ≤ g) (hm : 100 ≤ m) :
    (minor g*m)^2+20*(tailBits g*m) +
      (headBits g*m+tailBits g*m)*(2*(minor g*m)+1) ≤
      (headBits g*m+tailBits g*m)*(tailBits g*m) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hg
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hm
  unfold minor headBits tailBits z y x
  zify
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma full_price (hg : 2 ≤ g) (hm : 100 ≤ m) :
    (major g*m + minor g*m)*(major g*m) + 20*(headBits g*m) +
      g*(headBits g*m)*(minor g*m+1) ≤
      g*(headBits g*m)*(tailBits g*m) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hg
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hm
  unfold major minor headBits tailBits z y x
  zify
  rw [← sub_nonneg]
  ring_nf
  positivity

end Erdos749.Coupled
