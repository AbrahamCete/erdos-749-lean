import Erdos749.Rectangles
import Mathlib.LinearAlgebra.Matrix.Rank

open Finset Real Filter
open scoped Pointwise Classical
noncomputable section
namespace Erdos749.Width

/-! The squared Hilbert-Schmidt norm of a finite doubly stochastic
matrix is at most its ordinary real rank. -/

open Module InnerProductSpace

variable {α : Type*} [Fintype α]

lemma matrix_contraction {M : Matrix α α ℝ} (hn : ∀ i j, 0 ≤ M i j)
    (hr : ∀ i, ∑ j, M i j = 1) (hc : ∀ j, ∑ i, M i j = 1)
    (x : α → ℝ) :
    ∑ j, (∑ i, M i j * x i)^2 ≤ ∑ i, x i ^ 2 := by
  calc
    _ ≤ ∑ j, ∑ i, M i j * (x i)^2 := by
      refine sum_le_sum fun j _ => ?_
      have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul univ
        (r := fun i => M i j * x i) (f := fun i => M i j)
        (g := fun i => M i j * (x i)^2) (fun i _ => hn i j)
        (fun i _ => mul_nonneg (hn i j) (sq_nonneg _)) (fun _ _ => le_of_eq (by ring))
      rwa [hc, one_mul] at h
    _ = _ := by
      rw [sum_comm]
      simp_rw [← Finset.sum_mul, hr, one_mul]

theorem stochastic_rank {M : Matrix α α ℝ} (hn : ∀ i j, 0 ≤ M i j)
    (hr : ∀ i, ∑ j, M i j = 1) (hc : ∀ j, ∑ i, M i j = 1) :
    ∑ i, ∑ j, M i j ^ 2 ≤ (M.rank:ℝ) := by
  let e : (α → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ α := (WithLp.linearEquiv 2 ℝ (α → ℝ)).symm
  let V := (Submodule.span ℝ (Set.range M.col)).map e.toLinearMap
  have he : finrank ℝ V = M.rank := by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact e.finrank_map_eq _
  let Y (j : α) : V :=
    ⟨e (M.col j), Submodule.mem_map.mpr ⟨M.col j,
      Submodule.subset_span (Set.mem_range_self j),rfl⟩⟩
  let B := stdOrthonormalBasis ℝ V
  have hy (j : α) : ∑ i, M i j ^ 2 = ‖Y j‖^2 := by
    change _ = ‖e (M.col j)‖^2
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl
  have hx (k : Fin (finrank ℝ V)) : ∑ j, ‖⟪B k, Y j⟫_ℝ‖^2 ≤ 1 := by
    let x := (B k).val
    have hh := matrix_contraction hn hr hc x.ofLp
    have heq (j : α) : ⟪B k, Y j⟫_ℝ = ∑ i, M i j * x.ofLp i := by
      change ⟪x,e (M.col j)⟫_ℝ = _
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Pi.star_apply, star_trivial]
      rfl
    simp_rw [heq, Real.norm_eq_abs, sq_abs]
    apply hh.trans
    have h : ‖x‖^2 = 1 := by
      change ‖B k‖ ^ 2 = 1
      rw [B.orthonormal.norm_eq_one, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    exact h.le
  rw [sum_comm]
  simp_rw [hy, ← B.sum_sq_norm_inner_right]
  rw [sum_comm]
  apply (sum_le_sum (s := univ) (fun k _ => hx k)).trans
  simp [he]

end Erdos749.Width
