import Erdos749.TrellisRows

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis


open scoped BigOperators
variable {Ω V : Type} [Fintype Ω] {X : Ω → ℝ} {a b q : ℝ} {p : ℕ} {s : Finset V}

lemma large_tilt (h : Light X b (2*a)) (hb : 0 < b) (ha : 0 ≤ a) :
    Safe (fun w => X w ≤ 6*a) (exp (-(a/b))) := by
  apply (h.tail hb (show (0 : ℝ) ≤ 1 by norm_num) (6*a)).weaken
  rw [← neg_div, exp_le_exp]
  apply div_le_div_of_nonneg_right _ hb.le
  nlinarith [exp_one_lt_three]

lemma small_exp (hq : 9 ≤ q) :
    exp (-(q^64)) ≤ 1/q^20002 := by
  have hp : 0 < q := by linarith
  have h₁ : (20002 : ℝ) ≤ q^5 := by
    exact le_trans (by norm_num : (20002 : ℝ) ≤ 9^5) (pow_le_pow_left₀ (by norm_num) hq _)
  have h₂ : (20002 : ℝ) * log q ≤ q^64 := by
    calc
      _ ≤ (20002 : ℝ) * q := mul_le_mul_of_nonneg_left (log_le_self hp.le) (by norm_num)
      _ ≤ q^5 * q := mul_le_mul_of_nonneg_right h₁ hp.le
      _ = q^6 := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  rw [exp_neg, one_div, inv_le_inv₀ (exp_pos _) (by positivity)]
  simpa only [Real.exp_nat_mul, exp_log hp] using
    exp_le_exp.mpr (show (↑(20002 : ℕ) : ℝ) * log q ≤ q^64 by exact_mod_cast h₂)

lemma fraction (hq : 0 < q) (n i : ℕ) (u v : ℝ) (h : u ≤ v / q^n) :
    u * (q^i / q^(i+i)) ≤ v / q^(n+i) := by
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  rw [pow_add, pow_add]
  field_simp

lemma quota_power (hp : 0 < p) (s : Finset V) :
    (p : ℝ)^64 ≤ quota p s / (p : ℝ)^1375 / (p : ℝ)^1060 := by
  rw [div_div, le_div_iff₀ (by positivity), ← pow_add, ← pow_add]
  exact quota_low

lemma coarse_cost (hp : 9 ≤ p)
    (h : Light X ((p : ℝ)^1060) (2 * quota p s / (p : ℝ)^1375)) :
    Safe (fun w => X w ≤ 6 * quota p s / (p : ℝ)^1375) (1/(p : ℝ)^20002) := by
  have hp0 := lt_of_lt_of_le (by decide : 0 < 9) hp
  rw [mul_div_assoc] at h ⊢
  exact (large_tilt h (by positivity) (div_nonneg (quota_pos hp0 s).le (by positivity))).weaken
    ((exp_le_exp.mpr (neg_le_neg (quota_power hp0 s))).trans
      (small_exp (by exact_mod_cast hp)))

end Erdos749.Trellis
