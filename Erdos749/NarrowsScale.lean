import Erdos749.NarrowsLane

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

open Timber (lag lag_eq)

lemma band_high : Tendsto band atTop atTop := tier_high.comp epoch_high

structure Mature (n : ℕ) : Prop where
  positive : 0 < n
  first : room 0 ≤ epoch n
  advanced : 256 ≤ band n
  started : lag ≤ slot n
  late : 2048 ≤ bits n
  slow : 1024*(band n+25) ≤ epoch n

lemma mature : ∀ᶠ n in atTop, Mature n := by
  filter_upwards [eventually_gt_atTop 0, epoch_high.eventually (eventually_ge_atTop (room 0)),
    band_high.eventually (eventually_ge_atTop 256),
    slot_high.eventually (eventually_ge_atTop lag), bits_high.eventually (eventually_ge_atTop 2048), power_eventually 1024]
    with n hn hr hj hl hd hp
  exact ⟨hn,hr,hj,hl,hd,hp⟩

namespace Mature

variable (h : Mature n)

include h

lemma narrow : 2^34*pitch n ≤ n := by
  have he := (pitch_mul h.first).le.trans (epoch_le h.positive)
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (by have := h.advanced;omega : 34 ≤ band n+24))).trans he

lemma high : n ≤ 2*(lane n).b := by
  have hw := strip_small n
  rw [lag_eq] at hw
  have he := h.narrow
  rw [high_def]
  norm_num at hw he
  omega

lemma low : (lane n).a = 8*pitch n := by
  apply min_eq_left
  have hh := h.high
  rw [high_def] at hh
  have he := h.narrow
  norm_num at he
  omega

lemma pitch_cap : 2^23 * pitch n ≤ n - (lane n).b := by
  have hp := pitch_ratio h.high
  have he := strip_large h.started
  rw [lag_eq] at he
  rw [high_def] at hp ⊢
  norm_num at he ⊢
  omega

lemma width_lower : 2^23*pitch n ≤ (lane n).width :=
  h.pitch_cap.trans (Nat.le_add_left _ _)

omit h in
lemma width_upper : (lane n).width ≤ 2^25*pitch n := by
  have ht := strip_width n
  rw [lag_eq] at ht
  exact ht.trans (Nat.mul_le_mul_right _ (by decide))

lemma thin : 5000*(lane n).a ≤ (lane n).width := by
  rw [h.low, ← mul_assoc]
  exact (Nat.mul_le_mul_right _ (by decide : 5000*8 ≤ 2^23)).trans h.width_lower

lemma lag_cost : (lane n).width ≤ 2^25*(lane n).a := by
  rw [h.low]
  exact (width_upper (n := n)).trans (Nat.mul_le_mul_left _ (by omega))

lemma crossing (hu : (lane n).b ≤ l) : (lane n).a ≤ (lane l).b := by
  have hi := h.high
  have hl := h.narrow
  have ht := strip_small l
  rcases le_total l n with hh|hh
  · have := pitch_mono hh
    rw [lag_eq] at ht
    rw [h.low,high_def]
    norm_num at ht hl
    omega
  · exact (lane n).left.trans (high_mono hh)

end Mature


lemma Mature.low_pos (h : Mature n) : 0 < (lane n).a := by
  rw [h.low]; exact Nat.mul_pos (by decide) (pitch_pos _)

lemma Mature.old_epoch (h : Mature n) (he : (lane n).a ≤ l) : power n ≤ epoch l := by
  rw [h.low] at he
  exact Nat.le_log_of_pow_le (by decide) (by change pitch n ≤ l; omega)

lemma Mature.reach (h : Mature n) (he : (lane n).a ≤ l) (hl : l ≤ n) :
    n < (pitch l)^2 := by
  have ht := h.old_epoch he
  have hh := h.slow
  have := band_mono hl
  refine (epoch_gt n).trans_le ?_
  rw [pitch, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold power at *; omega)

lemma Mature.delay (h : Mature n) (he : (lane n).a ≤ l) : n < l^2 := by
  apply (h.reach (l := n) ((lane n).left.trans (lane n).right) le_rfl).trans_le
  rw [h.low] at he
  exact Nat.pow_le_pow_left (by omega) _

lemma low_high : Tendsto (fun n => (lane n).a) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [mature, pitch_high.eventually (eventually_ge_atTop m)] with n hn hm
  rw [hn.low]
  omega

lemma width_high : Tendsto (fun n => (lane n).width) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_add_right ..) low_high

lemma Mature.reserve (h : Mature n) : purse n ^ 1000 ≤ pitch n := by
  rw [purse, ← pow_mul]
  have := h.slow
  exact Nat.pow_le_pow_right (by decide) (by unfold bits power; omega)

lemma Mature.width_reserve (h : Mature n) : purse n ^ 1000 ≤ (lane n).width :=
  h.reserve.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2^23)).trans h.width_lower)

lemma Mature.saved (h : Mature n) : purse n ^ 1024 ≤ n := by
  rw [purse, ← pow_mul]
  exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self (epoch n) 1024)).trans
    (epoch_le h.positive)

lemma Mature.log_upper (h : Mature n) : Real.log n ≤ (epoch n:ℝ)+1 := by
  have hn := h.positive
  have ht := log_le_log (by positivity : 0 < (n:ℝ))
    (show (n:ℝ) ≤ 2^(epoch n+1) by exact_mod_cast (epoch_gt n).le)
  rw [log_pow] at ht
  push_cast at ht
  nlinarith [log_two_lt_d9]

lemma Mature.log_lower (h : Mature n) : (epoch n:ℝ)/2 ≤ Real.log (lane n).width := by
  have hp := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^23)).trans h.width_lower
  have hq := log_le_log (by positivity : 0 < (2:ℝ)^power n)
    (show (2:ℝ)^power n ≤ (lane n).width by exact_mod_cast hp)
  have he : 8*(epoch n:ℝ) ≤ 9*(power n:ℝ) := by
    exact_mod_cast (by have := h.slow; unfold power; omega : 8*epoch n ≤ 9*power n)
  rw [log_pow] at hq
  nlinarith [log_two_gt_d9]

lemma bump_ok : ∀ᶠ n in atTop, (lane n).width ≤ 2^(lane n).bump := by
  filter_upwards [mature, low_high.eventually
    (eventually_step 1 (2^25) (by decide : 0 < 128))] with n hn hh
  rw [pow_one] at hh
  exact hn.lag_cost.trans ((Nat.mul_le_mul_left _ (Nat.le_succ _)).trans hh)

end Erdos749.Narrows
