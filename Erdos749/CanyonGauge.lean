import Erdos749.CanyonChoice

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Canyon
open Trellis Reef
open Real (exp log)


variable {a b c d h i j k l m n p r s t u v w B D E K L P Q R M N : ℕ}

/-! Width u corresponds to 16^u slots. Before crossing the old word
the natural weight is 4^(m-a), after crossing it decays as 2^(-(a-m)). -/

def gauge (m a : ℕ) := ((2:ℝ)^m / 2^a) * ((2:ℝ)^m / 2^min a m)

lemma gauge_pos (m a : ℕ) : 0 < gauge m a := by unfold gauge; positivity

lemma before (h : a ≤ m) : gauge m a = 4^(m-a) := by
  rw [gauge,min_eq_left h,div_eq_mul_inv,← pow_sub₀ _ (by norm_num) h,
    ← sq,← pow_mul,mul_comm (m-a),pow_mul]; norm_num

lemma after (h : m ≤ a) : gauge m a = 1/2^(a-m) := by
  rw [gauge,min_eq_right h,div_self (by positivity),mul_one,
    pow_sub₀ _ (by norm_num) h]
  field_simp

lemma spent (m a u : ℕ) : gauge m a ≤ 4^u * gauge m (a+u) := by
  have he : min (a+u) m ≤ min a m + u := by omega
  unfold gauge
  rw [show (4:ℝ) = 2*2 by norm_num,mul_pow,mul_mul_mul_comm ((2:ℝ)^u)]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · rw [pow_add]; exact le_of_eq (by field_simp)
  · calc
      _ = 2^u * ((2:ℝ)^m / 2^(min a m + u)) := by rw [pow_add]; field_simp
      _ ≤ _ := by gcongr;norm_num

lemma spent_late (h : m ≤ a) (u : ℕ) : gauge m a = 2^u * gauge m (a+u) := by
  rw [after h,after (by omega : m ≤ a+u),show a+u-m=a-m+u by omega,pow_add]
  field_simp

def band (B m a : ℕ) : ℝ := if m ≤ a then 1 else (B+1:ℝ)*gauge m a

lemma band_pos (B m a : ℕ) : 0 < band B m a := by
  unfold band
  have := gauge_pos m a
  split <;> positivity

def angle (m a u : ℕ) : ℝ := if m ≤ a then 1 + u * log 2 else 1

lemma angle_one (m a u : ℕ) : 1 ≤ angle m a u := by
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold angle
  split <;> first | exact le_add_of_nonneg_right (by positivity) | rfl

lemma angle_cover (u : ℕ) : (u:ℝ) ≤ 2*(1+u*log 2) := by
  have h : (1:ℝ)/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg u)]

lemma angle_exp (u : ℕ) : exp (1 + u*log 2) - 1 ≤ 3 * 2^u := by
  rw [Real.exp_add,← Real.log_pow,Real.exp_log (by positivity)]
  exact (sub_le_self _ (by norm_num : (0:ℝ) ≤ 1)).trans
    (mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (by positivity))

end Erdos749.Canyon
