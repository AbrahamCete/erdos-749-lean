import Erdos749.TimberGeometry

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Timber
open Trellis Harbor Splice

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}

def bits (n : ℕ) := epoch n/1024
def purse (n : ℕ) := 2^bits n

lemma purse_pos (n : ℕ) : 0 < purse n := by unfold purse; positivity
lemma purse_one (n : ℕ) : 1 ≤ purse n := purse_pos n

lemma bits_mono : Monotone bits :=
  fun _ _ h => Nat.div_le_div_right (epoch_mono h)

lemma purse_mono : Monotone purse := fun _ _ h => Nat.pow_le_pow_right (by decide)
  (bits_mono h)

lemma purse_dominates (A d : ℕ) : ∀ᶠ n in atTop, A*(epoch n+1)^d ≤ purse n :=
  epoch_high.eventually (eventually_step d A (by decide : 0 < 1024))

lemma bits_high : Tendsto bits atTop atTop :=
  (div_high (by decide : 0 < 1024)).comp epoch_high

lemma purse_high : Tendsto purse atTop atTop := by
  apply tendsto_atTop.2
  intro j
  filter_upwards [bits_high.eventually (eventually_ge_atTop j)] with n hn
  exact (Nat.lt_two_pow_self (n := j)).le.trans (Nat.pow_le_pow_right (by decide) hn)

lemma Mature.reserve (h : Mature n) : purse n ^ 800 ≤ pitch n := by
  rw [purse, ← pow_mul]
  have := h.slow
  exact Nat.pow_le_pow_right (by decide) (by unfold bits power; omega)

lemma Mature.width_reserve (h : Mature n) : purse n ^ 800 ≤ (lane n).width :=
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

end Erdos749.Timber
