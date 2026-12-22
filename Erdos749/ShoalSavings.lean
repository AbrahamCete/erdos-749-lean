import Erdos749.ShoalArchive

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Shoal
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

variable {P : Plate n} {R : Plate l} {F : Fleet} {A : Set ℕ} {b₀ B : ℝ}
  {W : Finset (Word (lane n).width)}

/-- Header cost, as a function of the logarithm of the horizon. -/
def swift (x : ℝ) := x * log (log x) / (log x)^2

namespace Ready
variable (h : Ready n K L B)
include h

lemma saving :
    (lane n).width * epoch n ≤ 2^66 * n * (band n + 65) := by
  have hw : epoch n ≤ 2^(band n+65)*(band n+65) := (tier_lt _).le
  have hp := (pitch_mul h.old.first).le.trans (epoch_le h.old.positive)
  have he : 2^(band n+65) = 2^(band n+24) * 2^41 := by
    rw [← pow_add]
  calc
    _ ≤ 2^25*pitch n*(2^(band n+65)*(band n+65)) := Nat.mul_le_mul Mature.width_upper hw
    _ = 2^66*(pitch n*2^(band n+24))*(band n+65) := by rw [he];ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp)

lemma epoch_cost : (epoch n:ℝ) ≤ 2*log n := by
  have he : log (lane n).width ≤ log n :=
    log_le_log (by linarith [h.width]) (by exact_mod_cast width_le n)
  linarith [h.old.log_lower]

lemma large_log : 0 < log n := by
  have he : (10:ℝ)^8 ≤ epoch n := by exact_mod_cast h.late
  linarith [h.epoch_cost]

lemma label_cost : (band n:ℝ)+65 ≤ 4*log (log n) := by
  have he : 2^(band n+64) ≤ epoch n := by
    exact (Nat.le_mul_of_pos_right _ (by positivity : 0 < (band n + 64))).trans
      (tier_fits h.old.first)
  have ht : (2:ℝ)^(band n+64) ≤ 2*log n :=
    le_trans (by exact_mod_cast he) h.epoch_cost
  have hln := h.large_log
  have hw := log_le_log (by positivity) ht
  rw [log_mul (by norm_num) hln.ne',log_pow] at hw
  push_cast at hw
  nlinarith [log_two_gt_d9,log_two_lt_d9,Nat.cast_nonneg (α:=ℝ) (band n)]

lemma saving_real :
    ((lane n).width:ℝ) * epoch n ≤ 2^68 * n * log (log n) := by
  have he : ((lane n).width:ℝ) * epoch n ≤ 2^66 * n * ((band n:ℝ)+65) :=
    by exact_mod_cast h.saving
  apply he.trans
  have hh := h.label_cost
  exact (mul_le_mul_of_nonneg_left hh (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) 66) (Nat.cast_nonneg n))).trans_eq (by ring)

theorem improve : tempo (lane n).width ≤ 2^71 * swift n := by
  have h1 : log n ≤ 2*epoch n := by
    have he : (10:ℝ)^8 ≤ epoch n := by exact_mod_cast h.late
    linarith [h.old.log_upper]
  have h2 : log n ≤ 4*log (lane n).width := by linarith [h.old.log_lower]
  have h3 := h.large_log
  rw [tempo,swift, ← mul_div_assoc,div_le_div_iff₀ h.log_pos (by positivity)]
  calc
    _ ≤ (lane n).width * ((2*(epoch n:ℝ))*(4*log (lane n).width)) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 h3.le (by positivity)) (by positivity)
    _ = (lane n).width * (epoch n:ℝ) * (8*log (lane n).width) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h.saving_real
      (by linarith [h.log_pos] : 0 ≤ 8*log (lane n).width)).trans_eq (by ring)

end Ready

lemma rising {x y : ℝ} (hx : exp 2 ≤ x) (hxy : x ≤ y) : swift x ≤ swift y := by
  have xp := (exp_pos _).trans_le hx
  have yp := xp.trans_le hxy
  have hl := (le_log_iff_exp_le xp).mpr hx
  have hr := log_le_log xp hxy
  have hu : 0 < log x := by linarith
  have hv := hu.trans_le hr
  have ht := log_le_sub_one_of_pos (div_pos (sqrt_pos.2 yp) (sqrt_pos.2 xp))
  rw [log_div (sqrt_pos.2 yp).ne' (sqrt_pos.2 xp).ne',
    log_sqrt yp.le, log_sqrt xp.le, le_sub_iff_add_le, le_div_iff₀ (sqrt_pos.2 xp)] at ht
  have hh : √x * log y ≤ √y * log x := by
    nlinarith only [ht,mul_nonneg (sub_nonneg.mpr (sqrt_le_sqrt hxy)) (sub_nonneg.mpr hl)]
  have he := pow_le_pow_left₀ (mul_nonneg (sqrt_nonneg _) hv.le) hh 2
  rw [mul_pow,mul_pow, sq_sqrt xp.le, sq_sqrt yp.le] at he
  rw [swift, swift, div_le_div_iff₀ (by positivity) (by positivity),
    mul_right_comm x, mul_right_comm y]
  exact mul_le_mul he (log_le_log hu hr) (log_nonneg (by linarith)) (by positivity)



lemma Ready.start (h : Ready n K L B) : exp 2 ≤ (n:ℝ) := by
  apply (le_log_iff_exp_le (by exact_mod_cast h.old.positive : 0 < (n:ℝ))).mp
  have he : (10:ℝ)^8 ≤ epoch n := by exact_mod_cast h.late
  linarith [h.epoch_cost]

lemma swift_nonneg {x : ℝ} (h : exp 2 ≤ x) : 0 ≤ swift x := by
  have hp := (exp_pos _).trans_le h
  have he := (le_log_iff_exp_le hp).mpr h
  have ht := log_nonneg (show 1 ≤ log x by linarith)
  unfold swift
  positivity

lemma Ready.save (h : Ready n K L B) (ht : 4^n ≤ N) :
    tempo (lane n).width ≤ 2^71 * swift (log N) := by
  apply h.improve.trans
  apply mul_le_mul_of_nonneg_left (rising h.start _) (by positivity)
  have he := log_le_log (by positivity : 0 < (4:ℝ)^n)
    (by exact_mod_cast ht : (4:ℝ)^n ≤ (N:ℝ))
  rw [log_pow,show (4:ℝ) = 2^2 by norm_num,log_pow] at he
  push_cast at he
  nlinarith [log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) n]

end Erdos749.Shoal
