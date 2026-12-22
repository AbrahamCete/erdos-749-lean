import Erdos749.NarrowsCove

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

/-- The gap occupies the middle half of a batch's time, not its
entire lifetime. Thus two nearby words see at most one interface. -/
def batch (n : ℕ) :=
  ((n-2^epoch n)/(2^100*pitch n))*pitch n

def Pre (n : ℕ) := n < 2^epoch n + 2^100*batch n + 2^98*pitch n
def Post (n : ℕ) := 2^epoch n + 2^100*batch n + 3*2^98*pitch n ≤ n

def lo (n : ℕ) := 8*pitch n
def Moving (n : ℕ) := lo n ≤ batch n ∧ ¬ Pre n ∧ ¬ Post n

def frontier (n : ℕ) := if Post n then batch n + pitch n else batch n
def place (n : ℕ) := if Moving n then batch n else lo n
def span (n : ℕ) := if Moving n then pitch n else 0
def tip (n : ℕ) := place n + span n
def opening (n : ℕ) := lo n + span n
def width (n : ℕ) := opening n + (n-edge n)

lemma pitch_batch (n : ℕ) : pitch n ∣ batch n := dvd_mul_left _ _
lemma pitch_lo (n : ℕ) : pitch n ∣ lo n := dvd_mul_left _ _
lemma pitch_frontier (n : ℕ) : pitch n ∣ frontier n := by
  unfold frontier; split
  · exact dvd_add (pitch_batch n) dvd_rfl
  exact pitch_batch n

lemma pitch_place (n : ℕ) : pitch n ∣ place n := by
  unfold place; split
  · exact pitch_batch n
  exact pitch_lo n

lemma pitch_tip (n : ℕ) : pitch n ∣ tip n := by
  apply dvd_add (pitch_place _)
  unfold span; split
  · exact dvd_rfl
  exact dvd_zero _

lemma lo_place (n : ℕ) : lo n ≤ place n := by
  unfold place; split
  · rename_i h; exact h.1
  exact le_rfl

lemma lo_mono (h : l ≤ n) : lo l ≤ lo n := Nat.mul_le_mul_left _ (pitch_mono h)

lemma span_le (n : ℕ) : span n ≤ pitch n := by unfold span; split <;> omega
lemma open_le (n : ℕ) : opening n ≤ 9*pitch n := by
  have := span_le n; unfold opening lo;omega

lemma place_tip (n : ℕ) : place n ≤ tip n := Nat.le_add_right _ _

lemma pre_frontier (h : Pre n) : frontier n = batch n := by
  rw [frontier,ite_eq_right]
  unfold Post
  unfold Pre at h
  norm_num at h ⊢
  omega

lemma batch_high (n : ℕ) : n < 2^epoch n + 2^100*(batch n + pitch n) := by
  have hh := Nat.lt_mul_div_succ (n-2^epoch n) (Nat.mul_pos (by decide : 0 < 2^100) (pitch_pos n))
  rw [mul_assoc, mul_comm (pitch n), Nat.add_mul,one_mul] at hh
  unfold batch
  omega

lemma frontier_right (n : ℕ) : frontier n ≤ batch n + pitch n := by
  unfold frontier;split <;> omega

lemma frontier_left (n : ℕ) : batch n ≤ frontier n := by
  unfold frontier;split <;> omega

namespace Mature
variable (h : Mature n)
include h

lemma batch_low : 2^epoch n + 2^100*batch n ≤ n := by
  have hh := Nat.div_mul_le_self (n-2^epoch n) (2^100*pitch n)
  rw [mul_left_comm] at hh
  have := epoch_le h.positive
  unfold batch
  omega

lemma batch_end : batch n + pitch n ≤ cove n := by
  have hu := h.cove_top
  rw [show (101:ℕ)=100+1 by rfl,pow_succ',mul_assoc,h.cove_eq] at hu
  apply divisor (pitch_batch n) h.cove_dvd
  apply Nat.lt_of_mul_lt_mul_left (a := 2^100)
  rw [h.cove_eq]
  have := h.batch_low
  omega

lemma frontier_end : frontier n ≤ cove n := (frontier_right n).trans h.batch_end

lemma lo_end : lo n + pitch n ≤ cove n := by
  have hh := h.cove_wide
  norm_num at hh
  unfold lo;omega

lemma tip_end : tip n ≤ cove n := by
  unfold tip place span
  split
  · exact h.batch_end
  have := h.lo_end
  omega

lemma opening_small : 5000*opening n ≤ width n := by
  have hf := h.pitch_cap
  rw [high_def] at hf
  norm_num at hf
  have := open_le n
  unfold width;omega

lemma width_lower' : 2^23 * pitch n ≤ width n :=
  h.pitch_cap.trans (Nat.le_add_left _ _)

omit h in
lemma width_upper' : width n ≤ 2^25*pitch n := by
  have he := strip_small n
  rw [Timber.lag_eq] at he
  have := open_le n
  unfold width; norm_num at he ⊢; omega

lemma width_reserve' : purse n ^ 1000 ≤ width n :=
  h.reserve.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2^23)).trans h.width_lower')

end Mature

end Erdos749.Narrows
