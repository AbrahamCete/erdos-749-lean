import Erdos749.CubeMarginals

open Finset Real AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Joint

/-! Exponential budgets on both bad events. We charge a missing sum to
sets at distance at least s. The old overload argument has enough spare
margin in the exponential moment to pay for exponentially many tests. -/

variable (b : Coin) {n d s M : ℕ}

def quarter (n : ℕ) : Coin where
  p i := b.prob n i / 4
  pos i := div_nonneg (b.prob_pos _ _) (by norm_num)
  bound i := by linarith [b.prob_le n i]

lemma quarter_cost (n) (U : Finset ℕ) :
    ∏ i ∈ U, (quarter b n).p i = b.cost n U / 4^U.card := by
  simp [quarter,Coin.cost,prod_div_distrib]

lemma quarter_budget (h : 8*((d:ℝ)+s+1) ≤ b.total n) :
    2 * (2:ℝ)^(d+s) * (quarter b n).E (slots n) (fun B => (1/2:ℝ)^B.card) ≤ 1 := by
  have he : (quarter b n).E (slots n) (fun B => (1/2:ℝ)^B.card) ≤ exp (-(b.total n/8)) := by
    rw [Coin.transform, Coin.total, Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum]
    apply prod_mono
    · intro i _
      exact add_nonneg (mul_nonneg ((quarter b n).pos _) (by norm_num))
        (sub_nonneg.mpr ((quarter b n).bound _))
    intro i _
    change (b.prob n i/4) * (1/2) + (1-b.prob n i/4) ≤ _
    linarith [Real.add_one_le_exp (-(b.prob n i/8))]
  rw [Real.exp_neg] at he
  apply le_trans (mul_le_mul_of_nonneg_left he (by positivity))
  rw [← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul,mul_comm,← pow_succ]
  apply le_trans (pow_le_pow_left₀ (by norm_num)
    (show (2:ℝ) ≤ exp 1 by linarith [Real.add_one_le_exp 1]) _)
  rw [← exp_nat_mul,Real.exp_le_exp]
  push_cast
  linarith

lemma exp_bound : exp 1 ≤ 29/10 := by
  have hh : exp (1/10) ≤ (10:ℝ)/9 := by
    have := Real.add_one_le_exp (-(1/10))
    rw [exp_neg] at this
    have he := (le_inv_comm₀ (by norm_num : 0 < (-(1/10)+1:ℝ)) (exp_pos _)).mp this
    norm_num at he
    exact he
  have he := pow_le_pow_left₀ (exp_pos _).le hh 10
  rw [← exp_nat_mul] at he
  norm_num at he
  linarith

lemma dilute (h : b.total n ≤ 2*M) :
    2^M * ∑ U ∈ (slots n).powerset,
      (if 24*M < U.card then 4^U.card * b.cost n U else 0) ≤ 1 := by
  have hh : (2:ℝ)^M * ∑ U ∈ (slots n).powerset, 12^U.card * b.cost n U ≤ 3^(24*M) := by
    calc
      _ = 2^M * ∏ i ∈ slots n, (12*b.prob n i + 1) := by
        rw [prod_add]
        simp [Coin.cost,prod_mul_distrib,prod_const,mul_one]
      _ ≤ 2^M * exp (∑ i ∈ slots n, 12*b.prob n i) := by
        rw [Real.exp_sum]
        exact mul_le_mul_of_nonneg_left
          (prod_mono (fun _ _ => add_nonneg (mul_nonneg (by norm_num) (b.prob_pos _ _))
            zero_le_one) (fun _ _ => Real.add_one_le_exp _)) (by positivity)
      _ ≤ 2^M * (exp 1)^(24*M) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← exp_nat_mul,Real.exp_le_exp,← Finset.mul_sum]
        unfold Coin.total at h
        push_cast
        linarith
      _ ≤ 2^M * ((29:ℝ)/10)^(24*M) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le exp_bound _) (by positivity)
      _ ≤ _ := by
        rw [pow_mul,pow_mul,← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (3:ℝ)^(24*M))
  rw [mul_one,mul_left_comm]
  apply le_trans _ hh
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  refine sum_le_sum fun U _ => ?_
  split
  · next hU =>
      rw [← mul_assoc,show (12:ℝ) = 3*4 by norm_num,mul_pow]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hU.le) (by positivity))
        (b.cost_pos n U)
  · rw [mul_zero]
    exact mul_nonneg (by positivity) (b.cost_pos n U)

end Erdos749.Moment.Joint
