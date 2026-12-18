import Erdos749.MaskRows

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Janson

/-!
Sum the contribution of overlapping tuples by separating the rows.
The function U will ultimately be a difference multiplicity.
-/

variable {X : Type} {q M k s : ℕ}

def meets (a b : Fin s → X) : ℝ :=
  ((univ.filter fun p : Fin s × Fin s => a p.1 = b p.2).card : ℝ)

lemma bonus_sum (a b : Fin s → X) (q : ℕ) :
    ∑ p : Fin s × Fin s, bonus q (a p.1) (b p.2) = (s:ℝ)^2 + (q:ℝ) * meets a b := by
  have he (x y : X) : bonus q x y = 1 + if x = y then (q:ℝ) else 0 := by
    by_cases h : x = y <;> simp [h,bonus]
  simp_rw [he]
  rw [sum_add_distrib,← sum_filter]
  simp [meets,sq,mul_comm]

lemma sum_tuples (f : Fin k → Fin s × Fin s → ℝ) :
    (∑ a : Fin k → Fin s, ∑ b : Fin k → Fin s, ∏ i, f i (a i,b i)) =
    ∏ i, ∑ p, f i p := by
  let e := Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => Fin s) (fun _ => Fin s)
  let F (z : (Fin k → Fin s) × (Fin k → Fin s)) := ∏ i, f i (z.1 i,z.2 i)
  have he := Equiv.sum_comp e F
  rw [Fintype.sum_prod_type] at he
  rw [Fintype.prod_sum]
  exact he.symm

def rowBound (f : Chart X M k s) (U : Fin M → Fin M → ℝ) :=
  ∀ n m i, meets (f n i) (f m i) ≤ U n m

lemma by_rows [NeZero q] {f : Chart X M k s} {U : Fin M → Fin M → ℝ}
    (hu : rowBound f U) (n m : Fin M) :
    (∑ a : Fin k → Fin s, ∑ b : Fin k → Fin s,
      pairPrice q (picks f (n,a)) (picks f (m,b))) ≤
    ((q:ℝ)⁻¹ ^ k)^2 * (((s:ℝ)^2 + q * U n m)^k - ((s:ℝ)^2)^k) := by
  let B (i : Fin k) (p : Fin s × Fin s) := bonus q (f n i p.1) (f m i p.2)
  have hb : (∏ i, ∑ p, B i p) ≤ ((s:ℝ)^2 + q * U n m)^k := by
    have h := prod_le_prod₀ (s := univ) (f := fun i => ∑ p, B i p)
      (g := fun _ => (s:ℝ)^2 + q * U n m)
      (fun i _ => sum_nonneg fun p _ => by unfold B bonus; split <;> positivity)
      (fun i _ => by
        unfold B
        rw [bonus_sum]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (hu n m i) (by positivity)) _)
    simpa using h
  refine le_trans (sum_le_sum (fun a _ => sum_le_sum (fun b _ =>
      pair_cells (q := q) (fun i => f n i (a i)) (fun i => f m i (b i))))) ?_
  simp only [← Finset.mul_sum,sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply sub_le_sub
  · exact (sum_tuples B).trans_le hb
  · simp [sq,mul_pow]

lemma price_table [NeZero q] {f : Chart X M k s} {U : Fin M → Fin M → ℝ}
    (hu : rowBound f U) :
    dependency (picks f) q ≤
      ((q:ℝ)⁻¹ ^ k)^2 * ∑ n, ∑ m, (((s:ℝ)^2 + q * U n m)^k - ((s:ℝ)^2)^k) := by
  rw [dependency_eq]
  simp only [Words,Fintype.sum_prod_type,Finset.mul_sum]
  refine sum_le_sum fun n _ => ?_
  rw [sum_comm]
  exact sum_le_sum fun m _ => by_rows hu n m

end Erdos749.Janson
