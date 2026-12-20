import Erdos749.TimberScale

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Timber
open Trellis Harbor Splice

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}

structure Mature (n : ℕ) : Prop where
  positive : 0 < n
  first : room 0 ≤ epoch n
  advanced : 10 ≤ band n
  started : lag ≤ slot n
  slow : 16*(band n+25) ≤ epoch n

lemma mature : ∀ᶠ n in atTop, Mature n := by
  filter_upwards [eventually_gt_atTop 0, epoch_high.eventually (eventually_ge_atTop (room 0)),
    band_high.eventually (eventually_ge_atTop 10),
    slot_high.eventually (eventually_ge_atTop lag), power_eventually 16]
    with n hn hr hj hl hp
  exact ⟨hn,hr,hj,hl,hp⟩

namespace Mature

variable (h : Mature n)

include h

lemma narrow : 2^34*pitch n ≤ n := by
  have he := (pitch_mul h.first).le.trans (epoch_le h.positive)
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_right h.advanced 24))).trans he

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

lemma crossing (hu : (lane n).b < l) : (lane n).a ≤ (lane l).b := by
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

lemma Mature.old_tilt (h : Mature n) (he : (lane n).a ≤ l) (hl : l ≤ n)
    (hu : Mature l) : √(n:ℝ) ≤ (((lane l).a/2:ℕ):ℝ)/4 := by
  rw [hu.low,show 8*pitch l/2 = 4*pitch l by omega,Nat.cast_mul,Nat.cast_ofNat,
    mul_div_cancel_left₀ _ (by norm_num)]
  exact (Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast (h.reach he hl).le⟩)

lemma low_high : Tendsto (fun n => (lane n).a) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [mature, pitch_high.eventually (eventually_ge_atTop m)] with n hn hm
  rw [hn.low]
  omega

lemma width_high : Tendsto (fun n => (lane n).width) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_add_right ..) low_high

end Erdos749.Timber
