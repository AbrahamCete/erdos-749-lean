import Erdos749.TrellisFlat

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis

open scoped Pointwise
open Submodule Module
variable {K Y : Type} [Field K] {d : ℕ} {S T : Finset (Fin d)}
variable {j : Fin d → Fin d} {i k a b : Fin d} {x y : Fin d → Y → K}


lemma grade_reflect {w : Fin d → ℕ} (hw : 0 < w i) (c : K) (n : ℕ) :
    ((fun _ : Y => c) - x i)^n - (-x i)^n ∈ grade x w (w i * n - 1) := by
  let f := (fun _ : Y => c) - x i
  have hf : f ∈ grade x w (w i) := (grade x w (w i)).sub_mem (grade_const _) (grade_var i)
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simpa using (grade_const (x := x) (w := w) (s := w i * 1 - 1) c)
    | succ n =>
      have hn : 0 < w i * (n+1) := by positivity
      have g := grade_mul (grade_pow hf (n+1)) (grade_const (s := 0) c)
      have h := grade_mul ih (grade_var i)
      rw [Nat.mul_succ (w i) (n+1)]
      convert (grade x w (w i * (n+1) + w i - 1)).sub_mem
        (mono_grade (by omega) g) (mono_grade (by omega) h) using 1
      unfold f
      ring

lemma grade_chart (hj : StrictMonoOn j S) (hi : i ∈ S)
    (hy : ∀ k, y k ∈ grade x (mass S j) (mass S j k)) :
    chart y (j i) - y i ^ power (j i) i ∈ grade x (mass S j)
      (mass S j i * power (j i) i - 1) := by
  rw [chart, ← add_sum_erase _ _ (mem_univ i), add_sub_cancel_left]
  apply Submodule.sum_mem
  intro k hk
  exact mono_grade (Nat.le_sub_one_of_lt (peak hj hi (mem_erase.mp hk).1))
    (grade_pow (hy k) _)

/-- The same explicit graph is bounded-representation in odd characteristic,
without imposing any condition on its affine intersections. -/
theorem self [Fintype Y] (h2 : (2 : K) ≠ 0)
    (sep : ∀ a b, (∀ i, x i a = x i b) → a = b)
    (u v : Fin d → K) (hs : ∀ i, x i + y i = fun _ => u i)
    (ht : ∀ i, chart x i + chart y i = fun _ => v i) :
    Fintype.card Y ≤ limit d := by
  let w := mass (univ : Finset (Fin d)) id
  have hy : ∀ i, y i = (fun _ => u i) - x i :=
    fun i => eq_sub_iff_add_eq.mpr ((add_comm ..).trans (hs i))
  have g : ∀ i, y i ∈ grade x w (w i) := by
    intro i
    rw [hy]
    exact (grade x w (w i)).sub_mem (grade_const _) (grade_var i)
  have hr : Reduction x w (degree d) := by
    intro i
    have hw : 0 < w i := mass_pos _
    have hd : 0 < degree d := by unfold degree; positivity
    refine ⟨Nat.mul_pos hw hd, ?_⟩
    apply upgrade (power_le i i) (Nat.mul_pos hw (power_pos _ _))
    let P := grade x w (w i * power i i - 1)
    have h₁ : chart x i + chart y i ∈ P := by rw [ht]; exact grade_const _
    have h₂ : chart x i - x i ^ power i i ∈ P :=
      grade_chart (j := id) (strictMono_id.strictMonoOn _) (mem_univ i) grade_var
    have h₃ : chart y i - y i ^ power i i ∈ P :=
      grade_chart (j := id) (strictMono_id.strictMonoOn _) (mem_univ i) g
    have h₄ : y i ^ power i i - x i ^ power i i ∈ P := by
      rw [hy]
      simpa only [(power_even i i).neg_pow] using
        grade_reflect (x := x) hw (u i) (power i i)
    have h₅ : (2 : K) • x i ^ power i i ∈ P := by
      rw [two_smul]
      convert P.sub_mem (P.sub_mem (P.sub_mem h₁ h₂) h₃) h₄ using 1
      abel
    simpa only [inv_smul_smul₀ h2] using P.smul_mem (2 : K)⁻¹ h₅
  simpa [limit] using hr.bound sep

end Erdos749.Trellis
