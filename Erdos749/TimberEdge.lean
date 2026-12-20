import Erdos749.TimberSlabs

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Timber
open Trellis Harbor Splice

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}

def Edge (n : ℕ) := wall (slot n) = n

@[simp] lemma wall_edge (i : ℕ) : Edge (wall i) := by simp [Edge]

lemma Edge.of_pow (r : ℕ) : Edge (2^r) := by
  have he := epoch_slot (2^r)
  have hh : epoch (2^r) = r := Nat.log_pow (by decide) _
  have hn : 0 < wall (slot (2^r)) := by
    have hu : wall 1 ≤ 2^r := by
      have hw : wall 1 = 1 := by rw [wall_succ,wall_zero,pitch,power,band,epoch]; simp
      rw [hw]
      exact Nat.one_le_two_pow
    exact (by have := wall_mono.monotone (slot_ge hu); have := wall_id 1; omega)
  exact le_antisymm (wall_le _) (by
    have ht := epoch_le hn
    rwa [he,hh] at ht)

lemma Edge.min (h : Edge a) (g : Edge b) : Edge (min a b) := by
  rcases le_total a b with hl|hl
  · rwa [min_eq_left hl]
  · rwa [min_eq_right hl]

lemma Edge.max (h : Edge a) (g : Edge b) : Edge (max a b) := by
  rcases le_total a b with hl|hl
  · rwa [max_eq_right hl]
  · rwa [max_eq_left hl]

lemma wall_lower (i d : ℕ) : wall i + d*pitch (wall i) ≤ wall (i+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, wall_succ (i+d), Nat.succ_mul, ← Nat.add_assoc]
    exact Nat.add_le_add ih (pitch_mono (wall_mono.monotone (Nat.le_add_right ..)))

lemma wall_upper (i d : ℕ) : wall (i+d) ≤ wall i + d*pitch (wall (i+d)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hp := pitch_mono (wall_mono.monotone (Nat.le_succ (i+d)))
    have hh := Nat.mul_le_mul_left d hp
    rw [← Nat.add_assoc, Nat.succ_mul, ← Nat.add_assoc]
    apply le_trans (b := wall (i+d) + pitch (wall (i+d+1)))
    · exact Nat.add_le_add_left hp _
    exact Nat.add_le_add_right (ih.trans (Nat.add_le_add_left hh _)) _

lemma wall_diff (h : i ≤ j) (d : ℕ) :
    wall (i+d) + wall j ≤ wall (j+d) + wall i := by
  induction d with
  | zero => simp [add_comm]
  | succ d ih =>
    have hp := pitch_mono (wall_mono.monotone (Nat.add_le_add_right h d))
    rw [← Nat.add_assoc, ← Nat.add_assoc, wall_succ (i+d), wall_succ (j+d)]
    omega

end Erdos749.Timber
