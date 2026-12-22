import Erdos749.KeelComplete
import Erdos749.FjordSummable

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Shoal
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z B C D H I J K L M N Q R T W : ℕ}

/-- The extra factor (j+64) in the two-strip clock was needed to pay for
a growing alphabet on each occupied slab. Clusters need only two colors. -/
def room (j : ℕ) := 2^(j+64)*(j+64)

lemma room_pos (j : ℕ) : 0 < room j := by unfold room; positivity

lemma room_twice (j : ℕ) : 2*room j ≤ room (j+1) := by
  rw [room,room,show j+1+64=j+64+1 by omega,pow_succ 2 (j+64),
    ← mul_assoc, mul_comm 2 (2^(j+64))]
  exact Nat.mul_le_mul_left _ (Nat.le_succ (j+64))

lemma room_bound (j : ℕ) : room (j+1) ≤ 4*room j := by
  rw [room,room,show j+1+64=j+64+1 by omega,pow_succ]
  nlinarith [Nat.two_pow_pos (j+64)]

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
  exact (Nat.le_mul_of_pos_right _ (by positivity : 0 < tier r+64)).trans (tier_fits hr)

lemma tier_high : Tendsto tier atTop atTop := by
  apply tendsto_atTop.2
  intro j
  filter_upwards [eventually_ge_atTop (room j)] with r hr
  exact le_tier hr

def band (n : ℕ) := tier (epoch n)
def power (n : ℕ) := epoch n - (band n + 24)
def pitch (n : ℕ) := 2^power n

lemma band_mono : Monotone band := tier_mono.comp epoch_mono
lemma pitch_pos (n : ℕ) : 0 < pitch n := by unfold pitch; positivity

lemma power_mono : Monotone power := by
  have hh : Monotone (fun r => r-(tier r+24)) := by
    apply monotone_nat_of_le_succ
    intro r
    have := tier_step r
    omega
  exact hh.comp epoch_mono

lemma pitch_mono : Monotone pitch := fun _ _ h => Nat.pow_le_pow_right (by decide)
  (power_mono h)

lemma pitch_ratio (h : i ≤ 2*j) : pitch i ≤ 2*pitch j := by
  unfold pitch
  rw [mul_comm, ← pow_succ]
  apply Nat.pow_le_pow_right (by decide)
  rcases le_total i j with hu|hu
  · exact (power_mono hu).trans (Nat.le_succ _)
  have := band_mono hu
  have := epoch_lower h
  unfold power
  omega

lemma pitch_dvd_epoch (n : ℕ) : pitch n ∣ 2^epoch n :=
  pow_dvd_pow _ (Nat.sub_le _ _)

lemma pitch_small (hn : room 0 ≤ epoch n) : band n + 24 ≤ epoch n := by
  have ht := (tier_log hn).trans (Nat.log_le_self _ _)
  unfold band
  omega

lemma pitch_mul (hn : room 0 ≤ epoch n) :
    pitch n * 2^(band n+24) = 2^epoch n := by
  rw [pitch, ← pow_add, power, Nat.sub_add_cancel (pitch_small hn)]

lemma pitch_lower (n : ℕ) : n < pitch n * 2^(band n+25) := by
  refine (epoch_gt n).trans_le ?_
  rw [pitch, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold power; omega)

end Erdos749.Shoal
