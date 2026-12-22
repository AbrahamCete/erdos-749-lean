import Erdos749.ReedScale

/-! A union bound over the compressed descriptions, not the low period. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

namespace Scale
open Real Draw

variable {u g h w a b q s t : ℕ}

lemma exp_bound (g : ℕ) : exp g ≤ (↑(4^g : ℕ) : ℝ) := by
  rw [Nat.cast_pow,← mul_one (g : ℝ),exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (by norm_num; linarith [exp_one_lt_d9]) _

lemma security {X m : ℕ} {L : ℝ} (hx : X ≤ 2^m) (hl : (m : ℝ) + 4 ≤ L) :
    (X : ℝ) * exp (-L) ≤ 1 / 8 := by
  have he : (X : ℝ) ≤ exp m := by
    refine le_trans (b:=(2:ℝ)^m) (by exact_mod_cast hx) ?_
    rw [← mul_one (m : ℝ),exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le _
  have hh : exp (4:ℝ) ≥ 8 := by
    rw [show (4:ℝ) = (4:ℕ) * (1:ℝ) by norm_num,exp_nat_mul]
    exact (by norm_num : (8:ℝ) ≤ 2^4).trans
      (pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le _)
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_
  rw [← exp_add]
  refine (exp_le_exp.mpr (by linarith : (m:ℝ) + -L ≤ -4)).trans ?_
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) hh

namespace Plan
variable (R : Plan u g h w a b q)
include R

lemma rate_hits :
    (↑(a * (b * 2^w)) : ℝ) * rate g u ≤ 64 * (4:ℝ)^u * (u : ℝ)^2 := by
  have hu : (1:ℝ) ≤ u := by exact_mod_cast R.one
  have H := Nat.cast_le (α:=ℝ) |>.mpr R.small
  push_cast at H ⊢
  refine (mul_le_mul_of_nonneg_right H (by unfold rate; positivity : 0 ≤ rate g u)).trans ?_
  rw [rate]
  calc
    _ = 64 * (4:ℝ)^u * u := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

lemma rate_edges :
    (↑(a * (q-1) * (2*a)) : ℝ) * (rate g u)^2 ≤ 16384 * (4:ℝ)^u * (u : ℝ)^2 := by
  have H := Nat.cast_le (α:=ℝ) |>.mpr R.double
  push_cast at H ⊢
  refine (mul_le_mul_of_nonneg_right H (sq_nonneg _)).trans (le_of_eq ?_)
  rw [rate]
  field_simp
  ring

lemma rate_forks :
    (exp g - 1) * (↑(a * (q-1) * (2*a * (2*a))) * (rate g u)^3) ≤ (1 : ℝ) := by
  refine (mul_le_mul_of_nonneg_right ((sub_le_self _ zero_le_one).trans (exp_bound g))
    (by unfold rate; positivity)).trans ?_
  rw [rate,div_pow,← mul_div_assoc,← mul_div_assoc,div_le_one (by positivity)]
  rw [← mul_assoc]
  exact_mod_cast R.triple

theorem finance :
    Rates (a * (q-1)) (2*a) (a * (b * 2^w))
      (rate g u) g (tilt g u) (size g u) (Scale.forks u) := by
  have hu : (1:ℝ) ≤ u := by exact_mod_cast R.one
  have hg : (1:ℝ) ≤ g := by exact_mod_cast R.tall
  have ht : 0 ≤ exp 1 - 1 := sub_nonneg.mpr (one_le_exp zero_le_one)
  have he : exp 1 - 1 ≤ 3 := by linarith [exp_one_lt_d9]
  refine ⟨by unfold rate; positivity,R.good,by linarith,?_,?_,?_⟩
  · have hh := mul_le_mul_of_nonneg_left R.rate_hits ht
    have hh' := mul_le_mul_of_nonneg_right he
      (by positivity : 0 ≤ 64 * (4:ℝ)^u * (u : ℝ)^2)
    unfold tilt size
    push_cast at hh ⊢
    linarith [mul_nonneg (show (0:ℝ) ≤ g by positivity) (sq_nonneg (u:ℝ)),
      show (0:ℝ) ≤ 4^u * (u:ℝ)^2 by positivity]
  · have hh := mul_le_mul_of_nonneg_left R.rate_edges ht
    have hh' := mul_le_mul_of_nonneg_right he
      (by positivity : 0 ≤ 16384 * (4:ℝ)^u * (u : ℝ)^2)
    unfold tilt size
    push_cast at hh ⊢
    linarith [mul_nonneg (show (0:ℝ) ≤ g by positivity) (sq_nonneg (u:ℝ)),
      show (0:ℝ) ≤ 4^u * (u:ℝ)^2 by positivity]
  · unfold Scale.forks tilt
    have hh := R.rate_forks
    push_cast at hh ⊢
    linarith [one_le_mul_of_one_le_of_one_le hg (one_le_pow₀ (n:=2) hu)]

end Plan
end Scale

end Erdos749.Reed
