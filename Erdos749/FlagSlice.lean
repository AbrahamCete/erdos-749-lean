import Erdos749.TrapParabola
import Erdos749.ProjectionGrowth

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Flag

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {p q t L : ℕ} {V : Finset ℕ}

/-!
A slice varies in just one *certified* digit. Higher digits are free.
At a fixed level r = q^j, the complementing labels in a common Sidon
alphabet are injective. Below this level all digits are fixed.
-/

structure Alphabet (V : Finset ℕ) (q M : ℕ) : Prop where
  small : ∀ x ∈ V, 2*x < q
  gap : ∀ x ∈ V, ∀ y ∈ V, x < y → x+M ≤ y
  sidon : ∀ n : ℕ, ways V V n ≤ 2

structure Slice (V T : Finset ℕ) (q r : ℕ) where
  center : ℕ
  mark : ℕ → ℕ
  mem : ∀ x ∈ T, mark x ∈ V
  inj : Set.InjOn mark T
  eq : ∀ x ∈ T, x % (r*q) + r*mark x = center

def selected (V : Finset ℕ) (q : ℕ) (T : Finset ℕ) :=
  ∃ j : ℕ, Nonempty (Slice V T q (q^j))

lemma Slice.congruent (f : Slice V T q r) (hx : a ∈ T) :
    a + r*f.mark a ≡ f.center [MOD r*q] := by
  rw [← f.eq a hx]
  exact (Nat.mod_modEq _ _).symm.add_right _

lemma Slice.lower (f : Slice V T q r) (hx : a ∈ T) : a ≡ f.center [MOD r] := by
  rw [← f.eq a hx]
  show a%r = (a%(r*q)+r*f.mark a)%r
  rw [Nat.add_mul_mod_self_left,Nat.mod_mul_right_mod]

lemma Slice.unique (f : Slice V T q r) (hr : 0 < r)
    (hx : a ∈ T) (hy : b ∈ T) (he : a ≡ b [MOD r*q]) : a = b := by
  have hh := (f.eq a hx).trans (f.eq b hy).symm
  rw [show a%(r*q) = b%(r*q) from he] at hh
  exact f.inj hx hy (Nat.eq_of_mul_eq_mul_left hr (Nat.add_left_cancel hh))

lemma Slice.mark_gap (f : Slice V T q r) (hr : 0 < r) (hv : Alphabet V q M)
    (hx : a ∈ T) (hy : b ∈ T) (hab : a < b) : a+M ≤ b := by
  by_contra! h
  have h₁ := f.mem a hx
  have h₂ := f.mem b hy
  have hm : f.mark a ≠ f.mark b := fun he => hab.ne (f.inj hx hy he)
  have he : r*f.mark a ≡ b-a + r*f.mark b [MOD r*q] := by
    have hu := (f.congruent hx).trans (f.congruent hy).symm
    rw [show b + r*f.mark b = a + (b-a + r*f.mark b) by omega] at hu
    exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) hu
  have hl : r*f.mark a < r*q := Nat.mul_lt_mul_of_pos_left
    (by have := hv.small _ h₁; omega) hr
  have hg : M ≤ r*M := Nat.le_mul_of_pos_left _ hr
  have hh : M ≤ f.mark a ∨ M ≤ f.mark b := by
    rcases lt_or_gt_of_ne hm with ht|ht
    · have := hv.gap _ h₁ _ h₂ ht
      omega
    · have := hv.gap _ h₂ _ h₁ ht
      omega
  have hr' : b-a + r*f.mark b < r*q := by
    have ht : M+f.mark b < q := by
      have := hv.small _ h₁
      have := hv.small _ h₂
      omega
    have := Nat.mul_lt_mul_of_pos_left ht hr
    rw [mul_add] at this
    omega
  have hz := he.eq_of_lt_of_lt hl hr'
  have hu : f.mark b < f.mark a := by
    by_contra! h'
    have := Nat.mul_le_mul_left r h'
    omega
  have := Nat.mul_le_mul_left r (hv.gap _ h₂ _ h₁ hu)
  rw [mul_add] at this
  omega

end Erdos749.Trap.Flag
