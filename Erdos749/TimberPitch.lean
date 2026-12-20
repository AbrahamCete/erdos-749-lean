import Erdos749.TimberClock

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Timber
open Trellis Harbor Splice

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}

def epoch (n : ℕ) := Nat.log 2 n
def band (n : ℕ) := tier (epoch n)
def power (n : ℕ) := epoch n - (band n + 24)
def pitch (n : ℕ) := 2^power n

lemma epoch_mono : Monotone epoch := Nat.log_monotone
lemma band_mono : Monotone band := tier_mono.comp epoch_mono
lemma band_high : Tendsto band atTop atTop := by
  apply tier_high.comp
  apply tendsto_atTop.2
  intro r
  filter_upwards [eventually_ge_atTop (2^r)] with i hi
  exact Nat.le_log_of_pow_le (by decide) hi

lemma epoch_high : Tendsto epoch atTop atTop := by
  apply tendsto_atTop.2
  intro r
  filter_upwards [eventually_ge_atTop (2^r)] with i hi
  exact Nat.le_log_of_pow_le (by decide) hi

lemma epoch_le (hn : 0 < n) : 2^epoch n ≤ n := Nat.pow_log_le_self _ hn.ne'
lemma epoch_gt (n : ℕ) : n < 2^(epoch n+1) := Nat.lt_pow_succ_log_self (by decide) _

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

lemma epoch_lower (h : i ≤ 2*j) : epoch i ≤ epoch j + 1 := by
  by_cases hp : i = 0
  · subst i; simp [epoch]
  have hi := epoch_le (Nat.pos_of_ne_zero hp)
  have he := epoch_gt j
  apply Nat.le_of_lt_succ
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_succ 2 (epoch j+1)]
  omega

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

end Erdos749.Timber
