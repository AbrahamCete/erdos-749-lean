import Erdos749.NarrowsMenu

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Narrows
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Roof roof attic lifts Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

variable {P : Plate n} {R : Plate l} {F : Fleet} {A : Set ℕ} {b₀ B : ℝ}
  {W : Finset (Word (desk n).width)}

set_option exponentiation.threshold 2048

lemma small_saving (h : Ready n K L B) (l : ℕ) :
    5000*saving n l ≤ (desk n).width := by
  unfold saving
  split
  · simp
  have hh : 5000 ≤ purse n := by have := h.big; omega
  apply (Nat.mul_le_mul_right _ hh).trans
  rw [← pow_succ']
  exact h.reserve (by decide)

def massCost (B : ℝ) (n l : ℕ) := B*((purse n:ℝ)^2 / 2^saving n l)

lemma charge (h : Ready n K L B) (hB : 0 < B)
    (hw : W.card ≤ purse n ^ 2 * 2^((desk n).width-saving n l)) :
    B * demand (desk n).width W ≤ massCost B n l := by
  apply mul_le_mul_of_nonneg_left _ hB.le
  have hh := small_saving h l
  apply max_le
  · have hd : (1:ℝ) ≤ purse n := by exact_mod_cast purse_pos n
    apply le_trans _ (div_le_div_of_nonneg_right (one_le_pow₀ hd) (by positivity))
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he := Nat.mul_le_mul_right (2^saving n l) hw
  rw [mul_assoc, ← pow_add,Nat.sub_add_cancel (by omega)] at he
  exact_mod_cast he

lemma fund (h : Ready n K L B) (hB : 0 < B) (l : ℕ) :
    2*copies n*(16*massCost B n l) ≤ (purse n:ℝ)^4 / 2^saving n l := by
  have hc : (copies n:ℝ) ≤ purse n := by exact_mod_cast copies_le h.old
  have he : (32:ℝ)*B ≤ purse n := by linarith [h.cost]
  have hw := mul_le_mul hc he (by positivity) (by positivity)
  unfold massCost
  rw [le_div_iff₀ (by positivity)]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hw (sq_nonneg (purse n:ℝ))]

/-- At the single unseparated interface the tilt is logarithmic in
the header width; all other interactions use a power of the purse. -/
def tilt (n l : ℕ) : ℝ :=
  if l+run l = n then log (desk n).width/2 else (purse n:ℝ)^512

lemma tilt_pos (h : Ready n K L B) (l : ℕ) : 0 < tilt n l := by
  unfold tilt
  split
  · exact half_pos h.log_pos
  exact pow_pos (by exact_mod_cast purse_pos n) _

lemma close_tilt (h : Ready n K L B) :
    exp (log (desk n).width/2) * (purse n:ℝ)^4 ≤ (desk n).width := by
  have hp := h.width
  have he : exp (log (desk n).width/2)^2 = (desk n).width := by
    rw [sq,← exp_add,add_halves,exp_log (by linarith)]
  have hq : ((purse n:ℝ)^4)^2 ≤ (desk n).width := by
    rw [← pow_mul]
    exact_mod_cast h.reserve (by decide : 4*2 ≤ 1000)
  conv_rhs => rw [← he,sq (exp _)]
  exact mul_le_mul_of_nonneg_left (le_of_sq_le_sq (hq.trans_eq he.symm) (by positivity))
    (by positivity)

lemma wide_tilt (h : Ready n K L B) :
    exp ((purse n:ℝ)^512) ≤ (2:ℝ)^(purse n^560) := by
  have hh := Nat.mul_le_mul_right (purse n^512) (by have := h.rich; omega : 4 ≤ purse n)
  rw [← pow_succ'] at hh
  have he : (4:ℝ)*(purse n:ℝ)^512 ≤ ((purse n^560:ℕ):ℝ) := by
    exact_mod_cast hh.trans (Nat.pow_le_pow_right (purse_pos n) (by decide : 513 ≤ 560))
  refine (exp_le_exp.mpr (show (purse n:ℝ)^512 ≤ ((purse n^560:ℕ):ℝ)/4 by
    linarith)).trans ?_
  simpa only [pow_zero,mul_one] using exp_low (purse n^560) 0 (by simp)

theorem tilted (h : Ready n K L B) (hB : 0 < B) (l : ℕ) :
    exp (tilt n l) * (2*copies n*(16*massCost B n l)) ≤ (desk n).width := by
  apply (mul_le_mul_of_nonneg_left (fund h hB l) (exp_pos _).le).trans
  unfold tilt saving
  split
  · simpa using close_tilt h
  have hp : (purse n:ℝ)^4 ≤ (desk n).width := by exact_mod_cast h.reserve (by decide : 4 ≤ 1000)
  apply le_trans _ hp
  rw [mul_div_assoc',div_le_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_left (wide_tilt h) (by positivity)

end Erdos749.Narrows
