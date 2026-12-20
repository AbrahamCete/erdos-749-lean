import Erdos749.SpliceStress

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Timber
open Trellis Harbor Splice

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}

def room (j : ℕ) := 2^(j+64)*(j+64)^2

lemma room_pos (j : ℕ) : 0 < room j := by unfold room; positivity

lemma room_twice (j : ℕ) : 2*room j ≤ room (j+1) := by
  rw [room,room,show j+1+64=j+64+1 by omega,pow_succ 2 (j+64),
    ← mul_assoc, mul_comm 2 (2^(j+64))]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ (j+64)) 2)

lemma room_bound (j : ℕ) : room (j+1) ≤ 8*room j := by
  rw [room,room,show j+1+64=j+64+1 by omega,pow_succ]
  calc
    _ ≤ 2^(j+64)*2 * (2*(j+64))^2 := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by ring

lemma room_mono : StrictMono room := by
  apply strictMono_nat_of_lt_succ
  intro i
  have := room_pos i
  have := room_twice i
  omega

def tier (r : ℕ) := Nat.findGreatest (fun j => room j ≤ r) r

lemma tier_fits (hr : room 0 ≤ r) : room (tier r) ≤ r :=
  Nat.findGreatest_spec (P := fun i => room i ≤ r) (Nat.zero_le _) hr

lemma le_tier (h : room j ≤ r) : j ≤ tier r :=
  Nat.le_findGreatest (P := fun i => room i ≤ r)
    (le_trans (show j ≤ room j from room_mono.id_le _) h) h

lemma tier_lt (r : ℕ) : r < room (tier r+1) := by
  exact lt_of_not_ge (fun h => (Nat.not_succ_le_self _) (le_tier h))

lemma tier_low (hr : r < room 0) : tier r = 0 := by
  unfold tier
  apply Nat.findGreatest_eq_zero_iff.mpr
  intro i _ _ hi
  exact hr.not_ge ((room_mono.monotone (Nat.zero_le _)).trans hi)

lemma tier_mono : Monotone tier := by
  intro i j hij
  rcases le_or_gt (room 0) i with h|h
  · exact le_tier ((tier_fits h).trans hij)
  · rw [tier_low h]; exact Nat.zero_le _

lemma tier_step (r : ℕ) : tier (r+1) ≤ tier r + 1 := by
  rcases le_or_gt (room 0) (r+1) with h|h
  · exact room_mono.le_iff_le.mp ((tier_fits h).trans (tier_lt r))
  · rw [tier_low h]; exact Nat.zero_le _

lemma tier_log (hr : room 0 ≤ r) : tier r + 64 ≤ Nat.log 2 r := by
  apply Nat.le_log_of_pow_le (by decide)
  exact (Nat.le_mul_of_pos_right _ (by positivity : 0 < (tier r+64)^2)).trans (tier_fits hr)

lemma tier_high : Tendsto tier atTop atTop := by
  apply tendsto_atTop.2
  intro j
  filter_upwards [eventually_ge_atTop (room j)] with r hr
  exact le_tier hr

end Erdos749.Timber
