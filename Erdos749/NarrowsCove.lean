import Erdos749.NarrowsFleet

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Narrows
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

/-- Only the first 2^(-100) portion of an epoch is being rebinned.
The rest keeps the absolute pitch for that position. -/
def cove (n : ℕ) := 2^(epoch n-100)
def prior (n : ℕ) := 2^(epoch n-101)
def basePitch (n : ℕ) := pitch (prior n)
def newPitch (n : ℕ) := pitch (cove n)

lemma pitch_dvd (hl : i ≤ j) : pitch i ∣ pitch j := pow_dvd_pow _ (power_mono hl)

lemma cove_pos (n : ℕ) : 0 < cove n := by unfold cove; positivity

lemma cove_mono (hl : l ≤ n) : cove l ≤ cove n :=
  Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right (epoch_mono hl) 100)

lemma prior_le (n : ℕ) : prior n ≤ cove n := Nat.pow_le_pow_right (by decide) (by omega)

lemma edge_cove (n : ℕ) : Edge (cove n) := Edge.of_pow _

lemma divisor (hd : a ∣ b) (he : a ∣ c) (hb : b < c) : b+a ≤ c := by
  have := Nat.le_of_dvd (by omega : 0 < c-b) (Nat.dvd_sub he hd)
  omega

lemma earlier_epoch (h : l ≤ n) (hu : n ≤ 2*l) :
    epoch l = epoch n ∨ epoch l + 1 = epoch n := by
  have := epoch_mono h
  have := epoch_lower hu
  omega

namespace Mature

variable (h : Mature n)
include h

lemma epoch_large : 10^8 ≤ epoch n := le_trans
  (by norm_num [room] : 10^8 ≤ room 0) h.first

lemma cove_eq : 2^100 * cove n = 2^epoch n := by
  rw [cove,← pow_add,Nat.add_sub_of_le (by have := h.epoch_large;omega)]

lemma prior_eq : 2*prior n = cove n := by
  rw [prior, ← pow_succ',cove,show epoch n-101+1=epoch n-100 by
    have := h.epoch_large;omega]

lemma cove_bound : 2^100 * cove n ≤ n := h.cove_eq.le.trans (epoch_le h.positive)

lemma cove_top : n < 2^101 * cove n := by
  rw [show (101:ℕ)=100+1 by rfl,pow_succ',mul_assoc,h.cove_eq,←pow_succ']
  exact epoch_gt n

lemma cove_le : cove n ≤ n :=
  (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^100)).trans h.cove_bound

lemma cove_wide : 2^160*pitch n ≤ cove n := by
  rw [pitch, ← pow_add,cove]
  apply Nat.pow_le_pow_right (by decide)
  have := h.advanced
  have := h.slow
  unfold power; omega

lemma cove_dvd : pitch n ∣ cove n := by
  apply pow_dvd_pow
  have := h.advanced
  change power n ≤ epoch n - 100
  unfold power;omega

lemma before_high : 4*cove n ≤ (lane n).b := by
  have := h.high
  have hh := h.cove_bound
  norm_num at hh
  omega

lemma base_cost : pitch n ≤ 2^101*basePitch n := by
  have hp := (prior_le n).trans h.cove_le
  have he : epoch (prior n) = epoch n-101 := Nat.log_pow (by decide) _
  rw [pitch,basePitch,pitch,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := band_mono hp; unfold power; omega)

set_option exponentiation.threshold 2048 in
lemma big_pitch : purse n ^ 900 ≤ basePitch n := by
  have ht := h.base_cost
  have he : (2:ℕ)^101 ≤ purse n ^ 100 := by
    rw [purse, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by have := h.late; omega)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^101)
  exact (Nat.mul_le_mul_right _ he).trans (by rw [←pow_add]; exact h.reserve.trans ht)

end Mature

end Erdos749.Narrows
