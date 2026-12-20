import Erdos749.CubicEdge

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Cubic

lemma J_pos : ∀ᶠ n in atTop, 0 < J n := by
  filter_upwards [J_large.eventually (eventually_gt_atTop 0)] with n hn
  exact pos_of_mul_pos_right hn (by positivity : 0 ≤ (n:ℝ)+1)

lemma scaled {a : Seq} {c M : ℝ} (h : ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)*|a n-c*J n| ≤ M) :
    Tendsto (fun n => a n/J n) atTop (𝓝 c) := by
  apply tendsto_sub_nhds_zero_iff.mp
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
    (J_large.const_div_atTop M)
  filter_upwards [h,J_pos] with n he hn
  simp only [Function.comp_apply,div_sub' hn.ne',mul_comm (J n) c,abs_div,abs_of_pos hn]
  rw [div_le_div_iff₀ hn (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right he hn.le]

lemma unscale {a : Seq} {c : ℝ} (h : Tendsto (fun n => a n/J n) atTop (𝓝 c)) :
    Tendsto a atTop (𝓝 0) := by
  have he := h.mul J_zero
  rw [mul_zero] at he
  refine he.congr' ?_
  filter_upwards [J_pos] with n hn
  exact div_mul_cancel₀ _ hn.ne'

def δ (n : ℕ) := μ n-2

lemma δ_scaled : Tendsto (fun n => δ n/J n) atTop (𝓝 3) :=
  scaled ((eventually_ge_atTop 4).mono fun _ hn => μ_error hn)

lemma v_scaled : Tendsto (fun n => v n/J n) atTop (𝓝 8) :=
  scaled (Eventually.of_forall v_error)

lemma w_scaled : Tendsto (fun n => w n/J n) atTop (𝓝 0) := by
  have he := (central_half_zero.const_mul 50).mul v_scaled
  rw [mul_zero,zero_mul] at he
  refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg
    (w_bound n).1 (J_nonneg _)) ?_ he
  filter_upwards with n
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (w_bound n).2 (J_nonneg n)

lemma δ_zero : Tendsto δ atTop (𝓝 0) := unscale δ_scaled
lemma μ_limit : Tendsto μ atTop (𝓝 2) := tendsto_sub_nhds_zero_iff.mp δ_zero

lemma three_limit : Tendsto (moment coin 3) atTop (𝓝 8) := by
  have he := ((μ_limit.pow 3).sub ((μ_limit.const_mul 3).mul (unscale v_scaled))).add
    ((unscale w_scaled).const_mul 2)
  norm_num at he
  simpa only [show moment coin 3 = fun n => μ n^3-3*μ n*v n+2*w n from
    funext (moment_three coin)] using he

end Erdos749.Moment.Cubic
