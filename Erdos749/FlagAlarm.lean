import Erdos749.FlagGeneric

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Flag

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {p q t L : ℕ} {V : Finset ℕ}

/-! A logarithmic divided by double-logarithmic lower bound,
expressed first as an elementary integer inequality. -/

def costFactor (k m : ℕ) := 16 * span k m

def alarm (D B : Set ℕ) (k m : ℕ) :=
  ∃ᶠ n in atTop, n < mixed D B n ^ (costFactor k m * mixed D B n)

lemma price (hl : 16 ≤ L) (hr : L < r) (k m : ℕ) :
    horizon k m L ≤ r ^ (costFactor k m * r) := by
  have hh : root L ≤ r^2 := by
    unfold root
    rw [sq]
    exact Nat.mul_le_mul (by omega) hr.le
  unfold horizon height
  refine (Nat.pow_le_pow_left (Nat.pow_le_pow_left hh _) _).trans ?_
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by omega)
  rw [costFactor]
  nlinarith only [Nat.mul_le_mul_left (span k m) hr.le]

lemma test.alarm_of_many (ht : ∃ᶠ L in atTop, test D k m L)
    (hc : ∀ n, sumRep B n < 2^(k+1)) (hb : ∀ᶠ L in atTop, minimum k m L < (box B (height k m L)).card) : alarm D B k m := by
  apply frequently_atTop.mpr
  intro i
  obtain ⟨L,hL,hb,hl,hi⟩ :=
    (ht.and_eventually (hb.and
      ((eventually_ge_atTop 16).and (eventually_ge_atTop i)))).exists
  have hu : Cap (box B (height k m L)) k := by
    intro n
    have hh : compatible B B (2^(k+1)-1) :=
      fun n => by rw [self]; have := hc n; omega
    have hs : (box B (height k m L) : Set ℕ) ⊆ B := fun _ h => (mem_box.mp h).2
    have := (hh.mono hs hs).finite n
    have ht : 0 < 2^(k+1) := by positivity
    omega
  obtain ⟨n,h₁,h₂,h₃⟩ := hL _ (box_range _ _) hu hb B 0
    (fun x hx => by rw [zero_add]; exact (mem_box.mp hx).2)
  rw [zero_add] at h₁ h₂
  exact ⟨n,by have := tall k m L; omega,h₂.trans_le (price hl h₃ k m)⟩

def warn (D : Set ℕ) :=
  ∀ (k : ℕ) (B : Set ℕ), (∀ n, sumRep B n < 2^(k+1)) → 0 < (B+B).lowerDensity →
    alarm D B k k

theorem generic_alarm (hc : 4 ≤ c) :
    ∀ᶠ x in _root_.residual (Space c), warn (sequence x) :=
  (generic_tests hc).mono fun _ ht k _ h => fun hb => test.alarm_of_many (ht k k) h (critical k hb)

end Erdos749.Trap.Flag
