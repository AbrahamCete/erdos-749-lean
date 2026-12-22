import Erdos749.InletRadiant

/-! A bad shell is one containing even one prefix whose relative
shortfall is larger than a fixed multiple of n^(-1/1002). -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}

variable {R C J : ℕ}

open Erdos749.Reed

variable {S : ℕ → ℕ} {Z : ℕ → Finset ℕ} {A : Set ℕ}

def dark (A : Set ℕ) (n : ℕ) : Prop :=
  ∃ t, 2^n ≤ t ∧ t < 2^(n+1) ∧ (2^19*t)^1002 < n*#(misses A 0 t)^1002

def eclipses (A : Set ℕ) (n : ℕ) := (range n).filter (dark A)

lemma eclipsed : t ∈ eclipses A n ↔ t < n ∧ dark A t := by
  simp only [eclipses,mem_filter,mem_range]

lemma scale_id (e : ℕ) : scale e = (amp e)^1002 := by
  rw [amp,scale,← pow_mul,mul_comm]

set_option exponentiation.threshold 4096 in
lemma Window.ceil (h : Window e s) (hn : n ≤ 2*s) :
    n ≤ (4*amp e)^1002 := by
  have hh := hn.trans (Nat.mul_le_mul_left 2 h.hi.le)
  rw [← mul_assoc,← pow_succ',scale_id] at hh
  rw [mul_pow,show (4:ℕ)=2^2 by decide,← pow_mul]
  exact hh.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by decide)))

set_option exponentiation.threshold 2048 in
lemma good (h : Window e s) (hn : n ≤ 2*s)
    (ht : #(misses A 0 t)*amp e ≤ 65537*t) :
    n*#(misses A 0 t)^1002 ≤ (2^19*t)^1002 := by
  refine (Nat.mul_le_mul_right _ (h.ceil hn)).trans ?_
  rw [← mul_pow]
  apply Nat.pow_le_pow_left
  rw [mul_assoc, mul_comm (amp e)]
  omega

lemma radiant (hw : Window e s) (h : lit A s e)
    (hl : s+amp e ≤ n) (hu : n < s+span e) : ¬ dark A n := by
  rintro ⟨t,ht,ht',hh⟩
  have h₁ := (Nat.pow_le_pow_right (by decide) hl).trans ht
  have h₂ : t < endAt s e := ht'.trans_le (Nat.pow_le_pow_right (by decide)
    (show n+1 ≤ s+span e from hu))
  have h₃ : n ≤ 2*s := by have := hw.spacing; unfold span at hu; omega
  exact not_lt.mpr (good hw h₃ (h.full h₁ h₂)) hh

end Erdos749.Inlet
