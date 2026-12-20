import Erdos749.CascadeCompact
import Erdos749.CoupledExponent

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade

/-! Three independently labelled prime clocks with nested translations.
The numerator losses at fixed g are small enough to take the displayed
exponent itself, not just any exponent strictly below it. -/

def exponent (g : ℕ) : ℝ := 1/2 - 5/(48*g+10)

theorem below_half (g : ℕ) : exponent g < 1/2 :=
  sub_lt_self _ (by positivity)

theorem beats_coupled {g : ℕ} (hg : 4 ≤ g) : Coupled.exponent g < exponent g := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hg
  rw [Coupled.formula,exponent]
  unfold Coupled.x
  push_cast
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

lemma margin (n : ℕ) : exponent (n+4)*((width n+4:ℕ):ℝ) < scale n := by
  have hw : (width n:ℝ)+3068 = 491520*((n:ℝ)+4)^2+102400*((n:ℝ)+4) := by
    exact_mod_cast width_eq n
  rw [exponent,scale,rate_eq,Nat.cast_sub (by ring_nf; omega)]
  push_cast
  rw [show (width n:ℝ) = 491520*((n:ℝ)+4)^2+102400*((n:ℝ)+4)-3068 by linarith]
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

/-- At every unordered cap g ≥ 4, one infinite sequence with the claimed
lower bound on every sufficiently late prefix. -/
theorem power_growth {g : ℕ} (hg : 4 ≤ g) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2*g) ∧
      ∀ᶠ N : ℕ in atTop, (N:ℝ)^(exponent g) ≤ ((Erdos749.box A N).card : ℝ) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hg
  rw [Nat.add_comm 4 n]
  have he : 1 ≤ scale n := by rw [scale,rate_eq]; ring_nf; omega
  obtain ⟨A,hA,hc,h⟩ := geometric_growth (L := start n) (C := 2*(n+4))
    (by omega : 1 ≤ width n+4) he (by
      intro N
      simpa only [keep,radix,radixFor,← pow_mul] using finite_set n N)
  exact ⟨A,hA,hc,h _ (margin n)⟩

end Erdos749.Cascade
