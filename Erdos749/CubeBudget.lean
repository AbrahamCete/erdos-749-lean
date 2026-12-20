import Erdos749.CoinForce
import Erdos749.CubeExpand

/-!
Two exponential estimates. A half-sample of a fibre with mean ≥ 4(d+2)
has ≥ d+1 hits except on at most a quarter of its mass. Deleting a long
tail of light pairs costs at most one third of the central budget.
-/

open Finset Real
noncomputable section
namespace Erdos749.Moment

lemma exp_one_bound : exp 1 ≤ 3 := by
  have hh : exp (1/6) ≤ (6:ℝ)/5 := by
    have := Real.add_one_le_exp (-(1/6))
    rw [exp_neg] at this
    have he := (le_inv_comm₀ (by norm_num : 0 < (-(1/6)+1:ℝ)) (exp_pos _)).mp this
    norm_num at he
    exact he
  have he := pow_le_pow_left₀ (exp_pos _).le hh 6
  rw [← exp_nat_mul] at he
  norm_num at he
  linarith

namespace Coin
variable (b : Coin) {n d M : ℕ}

def half (n : ℕ) : Coin where
  p i := b.prob n i / 2
  pos i := div_nonneg (b.prob_pos _ _) (by norm_num)
  bound i := by linarith [b.prob_le n i]

lemma half_cost (n : ℕ) (U : Finset ℕ) :
    ∏ i ∈ U, (b.half n).p i = b.cost n U / 2^U.card := by
  simp [half,cost,prod_div_distrib]

lemma transform (S : Finset ℕ) (t : ℝ) :
    b.E S (fun B => t^B.card) = ∏ i ∈ S, (b.p i * t + (1-b.p i)) := by
  rw [prod_add]
  refine sum_congr rfl fun B _ => ?_
  rw [wt,prod_mul_distrib,prod_const]
  ring

lemma half_budget (h : 4*((d:ℝ)+2) ≤ b.total n) :
    4 * (2:ℝ)^d * (b.half n).E (slots n) (fun B => (1/2:ℝ)^B.card) ≤ 1 := by
  have he : (b.half n).E (slots n) (fun B => (1/2:ℝ)^B.card) ≤ exp (-(b.total n/4)) := by
    rw [transform, total, Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum]
    apply prod_mono
    · intro i _
      exact add_nonneg (mul_nonneg ((b.half n).pos _) (by norm_num))
        (sub_nonneg.mpr ((b.half n).bound _))
    intro i _
    change (b.prob n i/2) * (1/2) + (1-b.prob n i/2) ≤ _
    linarith [Real.add_one_le_exp (-(b.prob n i/4))]
  rw [Real.exp_neg] at he
  apply le_trans (mul_le_mul_of_nonneg_left he (by positivity))
  rw [← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul]
  have hl : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    _ = 2^(d+2) := by ring
    _ ≤ (exp 1)^(d+2) := pow_le_pow_left₀ (by norm_num) hl _
    _ ≤ _ := by rw [← exp_nat_mul, Real.exp_le_exp]; push_cast; linarith

lemma tail_budget (h : b.total n ≤ 2*M) :
    3 * ∑ U ∈ (slots n).powerset,
      (if 24*M < U.card then 4^U.card * b.cost n U else 0) ≤ 1 := by
  have hh : ∑ U ∈ (slots n).powerset, 12^U.card * b.cost n U ≤ 3^(24*M) := by
    calc
      _ = ∏ i ∈ slots n, (12*b.prob n i + 1) := by
        rw [prod_add]
        simp only [cost,prod_mul_distrib,prod_const,one_pow,mul_one]
      _ ≤ exp (∑ i ∈ slots n, 12*b.prob n i) := by
        rw [Real.exp_sum]
        exact prod_mono (fun _ _ => add_nonneg (mul_nonneg (by norm_num) (b.prob_pos _ _))
          zero_le_one) (fun _ _ => Real.add_one_le_exp _)
      _ ≤ (exp 1)^(24*M) := by
        rw [← exp_nat_mul,Real.exp_le_exp,← Finset.mul_sum]
        unfold total at h
        push_cast
        linarith
      _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le exp_one_bound _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (3:ℝ)^(24*M))
  rw [mul_one, ← mul_assoc, ← pow_succ, Finset.mul_sum]
  apply le_trans _ hh
  refine sum_le_sum fun U _ => ?_
  split
  · next hU =>
      rw [← mul_assoc,show (12:ℝ) = 3*4 by norm_num,mul_pow]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hU) (by positivity))
        (b.cost_pos n U)
  · rw [mul_zero]
    exact mul_nonneg (by positivity) (b.cost_pos n U)

end Coin
end Erdos749.Moment
