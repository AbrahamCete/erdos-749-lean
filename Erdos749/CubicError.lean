import Erdos749.CubicNewton

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Cubic

/-! The diagonal and the perturbation of the squared profile
both contribute only O(1/n), below the harmonic scale. -/

def z (i : ℕ) := central i ^ 3
def P (i : ℕ) := p i ^ 2

lemma z_step (i : ℕ) : ((i:ℝ)+1)*z i ≤ central i := by
  unfold z
  nlinarith only [mul_le_mul_of_nonneg_right (central_sq i) (central_pos i).le]

lemma z_sum (n : ℕ) : ∑ i ∈ range n, z i ≤ 2 := by
  have he (i : ℕ) : z i ≤ 2*(central i-central (i+1)) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (i:ℝ)+1)
    linarith only [central_step i,z_step i]
  refine (sum_le_sum (s := range n) fun i _ => he i).trans ?_
  rw [← mul_sum,sum_range_sub',central]
  linarith only [central_pos n]

lemma z_cross (n : ℕ) : ((n:ℝ)+1)*(z ⋆₀ b) n ≤ 3 := by
  have he : ((n:ℝ)+1)*(z ⋆₀ b) n ≤ (central ⋆₀ central) n + ∑ i ∈ range (n+1), z i := by
    rw [via_range,via_range,Finset.mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have hn : (n:ℝ) = i + ((n-i:ℕ):ℝ) := by
      exact_mod_cast (show n = i+(n-i) by have := mem_range.mp hi; omega)
    have h₁ := mul_le_mul (z_step i) (show b (n-i) ≤ central (n-i) by
      unfold b
      nlinarith [central_pos (n-i),central_le (n-i)]) (b_nonneg _) (central_pos _).le
    have hz : 0 ≤ z i := pow_nonneg (central_pos _).le _
    nlinarith only [h₁,mul_le_mul_of_nonneg_left (b_upper (n-i)) hz,
      mul_nonneg hz (b_nonneg (n-i)),congrArg (fun r : ℝ => r*(z i*b (n-i))) hn]
  rw [cc] at he
  linarith only [he,z_sum (n+1)]

lemma P_diff (i : ℕ) : |P i-4*b i| ≤ 2500*z i := by
  have he : P i-4*b i = d i*(p i+2*central i) := by
    unfold P b
    rw [p_eq]
    ring
  have hp := (p_range i).1
  have hc := (central_pos i).le
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ p i+2*central i)]
  refine (mul_le_mul (d_le i) (show p i+2*central i ≤ 52*central i by
    linarith [p_le i]) (by positivity) (by positivity)).trans ?_
  unfold z
  nlinarith only [show 0 ≤ central i^3 by positivity]

lemma P_le (i : ℕ) : |P i| ≤ 2500*b i := by
  unfold P b
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith only [pow_le_pow_left₀ (p_range i).1 (p_le i) 2]

lemma P_error (i j : ℕ) :
    |P i*P j-16*(b i*b j)| ≤ 6250000*(z i*b j+b i*z j) := by
  have he : P i*P j-16*(b i*b j) =
      (P i-4*b i)*P j + 4*b i*(P j-4*b j) := by ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have h₁ := mul_le_mul (P_diff i) (P_le j) (abs_nonneg _) (by
    unfold z; have := central_pos i; positivity)
  have h₂ := mul_le_mul (show |4*b i| ≤ 2500*b i by
    rw [abs_of_nonneg (mul_nonneg (by norm_num) (b_nonneg _))]
    linarith only [b_nonneg i]) (P_diff j) (abs_nonneg _) (by
      have := b_nonneg i; positivity)
  linarith only [h₁,h₂]

lemma square_error (n : ℕ) :
    ((n:ℝ)+1)*|(P ⋆₀ P) n-16*J n| ≤ 37500000 := by
  have he : |(P ⋆₀ P) n-16*J n| ≤ 6250000*((z ⋆₀ b) n+(b ⋆₀ z) n) := by
    unfold J conv
    rw [Finset.mul_sum,← sum_sub_distrib,← sum_add_distrib,Finset.mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => P_error _ _)
  rw [conv_comm b z] at he
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n:ℝ)+1),z_cross n]

end Erdos749.Moment.Cubic
