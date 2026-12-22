import Erdos749.FootprintBudget
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Torrent
open Width Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D K L M N R T W H : ℕ}
variable {A : Set ℕ} {F G S : Finset ℕ} {B δ η : ℝ}

/-!
Hilbert's finite quadratic inequality, with denominator i+j+2.  The
Schur row estimate uses the arctangent on a square-root grid.  There is
no rounding of π and the quadratic statement is valid for signed inputs.
-/

lemma atan_step {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    (y - x) / (1 + y^2) ≤ arctan y - arctan x := by
  obtain ⟨z,⟨hz,hzy⟩,he⟩ := exists_hasDerivAt_eq_slope arctan
    (fun z => 1 / (1 + z^2)) hxy continuous_arctan.continuousOn
    (fun z _ => hasDerivAt_arctan z)
  have hl := one_div_le_one_div_of_le (by positivity : 0 < 1 + z^2)
    (add_le_add_right (pow_le_pow_left₀ (hx.trans hz.le) hzy.le 2) 1)
  rw [he] at hl
  rw [le_div_iff₀ (sub_pos.mpr hxy)] at hl
  simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using hl

def root (i : ℕ) := √(pt i)

lemma root_pos (i : ℕ) : 0 < root i := Real.sqrt_pos.mpr (pt_pos _)
lemma root_sq (i : ℕ) : root i ^ 2 = pt i := Real.sq_sqrt (pt_pos _).le

lemma mesh (i j : ℕ) :
    root i / root j / den (i+j) ≤
      2 * (arctan (√(↑(j+1) : ℝ) / root i) - arctan (√(j:ℝ) / root i)) := by
  have hi := root_pos i
  have hj := root_pos j
  have hd := den_pos (i+j)
  have hl : √(j:ℝ) < root j :=
    Real.sqrt_lt_sqrt (by positivity) (show (j:ℝ) < pt j by unfold pt; linarith)
  have he : den (i+j) = root i ^ 2 + root j ^ 2 := by
    rw [root_sq, root_sq, den, pt, pt]
    push_cast
    ring
  have hp : ↑(j+1) = pt j := by simp [pt]
  rw [hp]
  change _ ≤ 2 * (arctan (root j / root i) - _)
  have hg : 1 ≤ 2 * root j * (root j - √(j:ℝ)) := by
    nlinarith [root_sq j, sq_nonneg (root j - √(j:ℝ)),
      Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) j), show pt j = ↑j + 1 by rfl]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (atan_step (by positivity : 0 ≤ √(j:ℝ) / root i)
      (div_lt_div_of_pos_right hl hi)) (show (0:ℝ) ≤ 2 by norm_num))
  rw [he]
  field_simp
  nlinarith

theorem row (S : Finset ℕ) (i : ℕ) :
    ∑ j ∈ S, root i / root j / den (i+j) ≤ π := by
  obtain ⟨N,hN⟩ := S.bddAbove
  let f := fun j : ℕ => arctan (√(j:ℝ) / root i)
  have hh : S ⊆ range (N+1) :=
    fun j hj => mem_range.mpr (Nat.lt_succ_iff.mpr (hN hj))
  refine (sum_le_sum_of_subset_of_nonneg hh (fun j _ _ =>
    div_nonneg (div_nonneg (root_pos _).le (root_pos _).le) (den_pos _).le)).trans ?_
  refine (sum_le_sum fun j _ => mesh i j).trans ?_
  change ∑ j ∈ range (N+1), 2 * (f (j+1) - f j) ≤ π
  rw [← Finset.mul_sum, sum_range_sub, show f 0 = 0 by simp [f]]
  linarith only [show f (N+1) < π / 2 from arctan_lt_pi_div_two _]

def half (f : ℕ → ℝ) (i j : ℕ) := f i ^ 2 * (root i / root j / den (i+j))

lemma split (f : ℕ → ℝ) (i j : ℕ) :
    2 * (f i * f j / den (i+j)) ≤ half f i j + half f j i := by
  unfold half
  rw [add_comm j i]
  have hi := root_pos i
  have hj := root_pos j
  have hd := den_pos (i+j)
  field_simp
  nlinarith only [sq_nonneg (f i * root i - f j * root j)]

theorem hilbert (S : Finset ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S, f i * f j / den (i+j) ≤ π * ∑ i ∈ S, f i ^ 2 := by
  have hs : ∑ i ∈ S, ∑ j ∈ S, half f i j ≤ π * ∑ i ∈ S, f i ^ 2 := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold half
    rw [← Finset.mul_sum, mul_comm π]
    exact mul_le_mul_of_nonneg_left (row S i) (sq_nonneg _)
  have h := sum_le_sum (s := S) fun i _ => sum_le_sum (s := S) fun j _ => split f i j
  simp only [← Finset.mul_sum, sum_add_distrib] at h
  rw [sum_comm (f := fun i j => half f j i)] at h
  linarith only [hs,h]

end Erdos749.Torrent
