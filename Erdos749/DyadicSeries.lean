import Erdos749.DyadicCompact
import Erdos749.PrimeSeries

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Dyadic
open Erdos749.Cube

/-!
Sufficiently many disjoint prime choices at polynomial height, using
the same rank bands as in the paired construction.
-/

set_option exponentiation.threshold 1024

def bandRoot (i : ℕ) := (i+4096)^8

lemma band_min (i : ℕ) : 4096 ≤ bandRoot i :=
  (show 4096 ≤ i+4096 by omega).trans
    (Nat.le_self_pow (by decide : 8 ≠ 0) (i+4096))

lemma band_lt {i j : ℕ} (h : i < j) : bandRoot i < bandRoot j :=
  Nat.pow_lt_pow_left (by omega : i+4096 < j+4096) (by decide)

lemma weight_le (i : ℕ) : weight i^144 ≤ (slots (bandRoot i)).card := by
  have hh : weight i ≤ (i+4096)^3 := by
    unfold weight toll
    have := Nat.mul_le_mul (Nat.mul_le_mul (show 4096 ≤ i+4096 by omega)
      (show i+1 ≤ i+4096 by omega)) (show i+2 ≤ i+4096 by omega)
    linarith
  rw [card_slots,bandRoot,← pow_mul]
  refine (Nat.pow_le_pow_left hh 144).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by decide)

lemma slot_height {i u : ℕ} (h : u ∈ slots (bandRoot i)) :
    u ≤ (i+4096)^512 := by
  have hh := (slot_bounds (band_min i) h).2.2
  rw [bandRoot,← pow_mul] at hh
  exact hh

lemma joint : Pools (fun i => slots (bandRoot i)) := by
  refine ⟨fun i _ h => (slot_bounds (band_min i) h).1,?_⟩
  intro i j _ hi hj
  rcases lt_trichotomy i j with h|h|h
  · exact (slot_separate (band_lt h) hi hj).elim
  · exact h
  · exact (slot_separate (band_lt h) hj hi).elim

structure Supply (x : ℕ → ℕ) : Prop where
  prime : ∀ i, Nat.Prime (x i)
  large : ∀ i, 2 < x i
  separate : Function.Injective x
  small : ∀ i, x i ≤ (i+4096)^512
  sidon : Sidon (family x)

/-- Every finite squarefree product of the selected primes, multiplied
by any nonnegative power of two, belongs to one Sidon set. -/
theorem supply : ∃ x : ℕ → ℕ, Supply x := by
  have hu (i : ℕ) (u : ℕ) (h : u ∈ slots (bandRoot i)) : u ≤ weight i^512 :=
    (slot_height h).trans (Nat.pow_le_pow_left (by unfold weight toll; nlinarith) _)
  obtain ⟨x,hx,hs⟩ := selection joint weight_le hu
  refine ⟨x,fun i => joint.prime i _ (hx i),?_,?_,fun i => slot_height (hx i),hs⟩
  · intro i
    have hh := (slot_bounds (band_min i) (hx i)).2.1
    exact (show 2 < bandRoot i by have := band_min i; omega).trans_le
      ((Nat.le_self_pow (by decide) _).trans hh)
  · intro i j he
    exact joint.separate i j (x i) (hx i) (he.symm ▸ hx j)

end Erdos749.Dyadic
