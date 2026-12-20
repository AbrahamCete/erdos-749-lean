import Erdos749.PascalGram
import Erdos749.Angular

/-!
A dual obstruction for every valid angular certificate, not just for
a fixed degree, grid discretization, list of affine rows or Bernstein test.
No conjecture about the existence of a bounded additive basis enters it.
-/

open Real MeasureTheory
open scoped Classical
noncomputable section
namespace Erdos749.Angular.Dual

lemma self_form (w : Row) (x y : ℝ) (h : x+y = 1) : 0 ≤ form w x y x y := by
  have hm : mid x y x y = 1 := by unfold mid; linarith
  have hi := (signal_result w (show 0 < mid x y x y by linarith)).2
  simp only [cooked, hm, div_one] at hi
  rw [← hi]
  exact integral_nonneg fun _ => mul_self_nonneg _

lemma rebate (w : Row) {z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1) :
    val (rowDiag w) z ≤ 2 * onGrid (rowGrid w) z z := by
  let x := (1+√z)/2
  let y := (1-√z)/2
  have h : x+y = 1 := by unfold x y; ring
  have h' : y+x = 1 := by linarith
  have he : z = (x-y)^2 := by rw [show x-y = √z by unfold x y; ring, sq_sqrt hz.1]
  rw [he, diag_exact _ _ _ h, grid_exact w x x y y h h, average]
  linarith [self_form w x y h, self_form w y x h']

lemma product_high (d : Data) :
    expect (sumP d.high rowDiag) ≤ 2 * expect (along d.kernel) := by
  have h : 0 ≤ expect (plus (times 2 (along d.kernel)) (times (-1) (sumP d.high rowDiag))) := by
    refine expect_nonneg fun z hz => ?_
    have hh := agg_mono d.high fun a => rebate a hz
    rw [mul_agg] at hh
    have hu : 0 ≤ agg d.product (fun p => val p z * val p z) :=
      agg_pos _ fun _ => mul_self_nonneg _
    simp only [val_plus, val_times, val_along, Data.kernel, grid_plus, grid_sum, grid_tensor, val_sum]
    push_cast
    linarith
  rw [expect_add, expect_mul, expect_mul] at h
  push_cast at h
  linarith

lemma diag_cancel (d : Data) : expect (sumP d.diag rowDiag) = (d.weight:ℝ) := by
  simp [Data.weight, expect_diag, agg, sq, Function.comp_def]

lemma affine_budget (l : List (P × ℤ)) (u : ℝ) :
    u * expect (sumP l fun p => times (2*p.2) p.1) ≤
    ((l.map fun p => p.2*p.2).sum:ℤ) + u^2 * joint (sumG l fun p => tensor p.1 p.1) := by
  simp only [expect_sum, joint_sum, expect_mul, joint_tensor]
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [agg_cons, agg_cons, List.map_cons, List.sum_cons]
    push_cast at ih ⊢
    linarith only [ih, sq_nonneg (u * expect a.1 - a.2)]

/-- An independent-mark law of ordered intensity u and factorial pair
intensity u² cannot violate the analytic side of the certificate. -/
theorem analytic (d : Data) (u : ℝ) (hu : 0 ≤ u) :
    u * (expect d.credit - 2*expect (along d.kernel)) ≤
      d.cost + u^2 * joint d.floorKernel := by
  have h : 0 ≤ joint (sumG d.low rowGrid) := by
    rw [joint_sum]; exact agg_pos _ joint_row
  simp only [Data.credit, expect_add, expect_mul, expect_one, diag_cancel, Data.cost,
    Data.floorKernel, joint_add, joint_one]
  have hb := affine_budget d.affine u
  push_cast at hb ⊢
  linarith only [mul_le_mul_of_nonneg_left (product_high d) hu,
    sq_nonneg (u*d.a-d.b), hb, mul_nonneg (sq_nonneg u) h]

variable {d : Data} {g : ℕ}

lemma lower_kernel (h : d.Valid g) : 1 + joint d.floorKernel ≤ joint d.kernel := by
  have hh := joint_nonneg h.strict
  simp only [Data.residual, joint_add, joint_mul, joint_one] at hh
  push_cast at hh
  linarith

lemma budget_kernel (h : d.Valid g) :
    2 * ((g:ℝ)-1) * (joint d.kernel - d.scale) ≤ expect (d.gainP g) := by
  have hh := joint_nonneg h.slack
  simp only [Data.slackGrid, joint_add, joint_mul, joint_one, joint_tensor, expect_one] at hh
  push_cast at hh
  linarith

lemma kernel_gap (h : d.Valid g) :
    (g:ℝ) * (joint d.kernel - d.scale) ≤ expect (d.gainP g) := by
  have hg : (2:ℝ) ≤ g := by exact_mod_cast h.gt
  rcases le_total (joint d.kernel) (d.scale:ℝ) with h₁ | h₁
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr h₁)).trans
      (expect_nonneg h.gain)
  · exact (mul_le_mul_of_nonneg_right (by linarith : (g:ℝ) ≤ 2*((g:ℝ)-1))
      (sub_nonneg.mpr h₁)).trans (budget_kernel h)

/-- Universal lower bound on the certificate cost. -/
theorem price (h : d.Valid g) : (g:ℝ)^2 * (d.scale+1:ℝ) ≤ d.cost := by
  have ha := analytic d g (Nat.cast_nonneg _)
  have he := kernel_gap h
  simp only [Data.gainP, expect_add, expect_mul, expect_one] at he
  push_cast at he
  linarith only [ha, mul_le_mul_of_nonneg_left he (Nat.cast_nonneg g : (0:ℝ) ≤ g),
    mul_le_mul_of_nonneg_left (lower_kernel h) (sq_nonneg (g:ℝ))]

theorem ceiling_gt (h : d.Valid g) : (g:ℝ)/4 < ceiling d g := by
  have hg : 0 < (g:ℝ) := by exact_mod_cast lt_trans Nat.zero_lt_one h.gt
  have hc : 0 < (d.scale:ℝ) := by exact_mod_cast h.sp
  rw [ceiling, lt_div_iff₀ (by positivity)]
  linarith only [price h, sq_pos_of_pos hg]

/-- At unordered cap four (ordered cap eight or nine) and above,
the full unrestricted Wave 1 certificate class cannot prove a gap. -/
theorem no_nine (h : d.Valid g) (hg : 4 ≤ g) : 1 < ceiling d g := by
  refine lt_of_le_of_lt ?_ (ceiling_gt h)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4), one_mul]
  exact_mod_cast hg

end Erdos749.Angular.Dual
