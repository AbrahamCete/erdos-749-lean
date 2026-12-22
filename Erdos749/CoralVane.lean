import Erdos749.CoralAxis
import Mathlib.LinearAlgebra.Vandermonde

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

variable {a b d h i j k l m n p r s t u v w D M N : ℕ}

open Matrix

lemma no_kernel {t : Fin d → S} (ht : Function.Injective t) {c : Fin d → S}
    (h : ∀ i : Fin d, ∑ j : Fin d, t i ^ j.val * c j = 0) : c = 0 :=
  Matrix.eq_zero_of_mulVec_eq_zero (M := vandermonde t)
    (det_vandermonde_ne_zero_iff.mpr ht) (funext h)

lemma no_cokernel {t : Fin d → S} (ht : Function.Injective t) {c : Fin d → S}
    (h : ∀ i : Fin d, ∑ j : Fin d, t j ^ i.val * c j = 0) : c = 0 :=
  Matrix.eq_zero_of_mulVec_eq_zero (M := (vandermonde t)ᵀ)
    (by rw [Matrix.det_transpose]; exact det_vandermonde_ne_zero_iff.mpr ht) (funext h)

/-- Recover the unknown coefficients in a subfield, not just over the ambient field. -/
lemma undo {L : Subfield S} {t : Fin d → S} (ht : Function.Injective t)
    (hl : ∀ i, t i ∈ L) {c : Fin d → S}
    (h : ∀ i : Fin d, (∑ j : Fin d, t i ^ j.val * c j) ∈ L) :
    ∀ j, c j ∈ L := by
  let f (i : Fin d) : L := ⟨t i, hl i⟩
  let y (i : Fin d) : L := ⟨_, h i⟩
  let x := (vandermonde f)⁻¹.mulVec y
  have hf : Function.Injective f := fun i j he => ht (congrArg Subtype.val he)
  have he : (vandermonde f).mulVec x = y := by
    unfold x
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hf)), Matrix.one_mulVec]
  have hx : c = fun i => (x i).val := by
    apply Matrix.mulVec_injective_of_isUnit (A := vandermonde t)
      ((Matrix.isUnit_iff_isUnit_det _).mpr
        (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr ht)))
    ext i
    have hh := congrArg Subtype.val (congrFun he.symm i)
    simpa [f,y,mulVec,dotProduct] using hh
  intro i
  rw [hx]
  exact (x i).property

namespace Pace
variable (q : Pace)

def trace (d : ℕ) (x : S) := ∑ i ∈ range d, q.turn i x

lemma trace_fixed {x : S} (h : x ∈ q.field d) : q.trace d x ∈ q.field 1 := by
  apply q.mem.mpr
  have he := sum_range_succ' (fun i => q.turn i x) d
  rw [sum_range_succ,q.turn_zero, q.mem.mp h] at he
  unfold trace
  rw [map_sum]
  conv_lhs =>
    enter [2,i]
    rw [← q.turn_add, Nat.add_comm]
  exact add_right_cancel he.symm

def vane (hd : 0 < d) (x : S) (i : Fin d) :=
  q.trace d (q.gen hd ^ i.val * x)

lemma vane_inj (hd : 0 < d) : Function.Injective (q.vane hd) := by
  intro x y he
  have h : (fun j : Fin d => q.turn j x - q.turn j y) = 0 := by
    apply no_cokernel (q.rank hd)
    intro i
    have hh := congrFun he i
    simp only [vane,trace,map_mul,map_pow, ← Fin.sum_univ_eq_sum_range] at hh
    simp only [mul_sub,sum_sub_distrib,hh,sub_self]
  simpa only [Fin.val_mk,q.turn_zero,Pi.zero_apply,sub_eq_zero] using
    congrFun h (⟨0,hd⟩ : Fin d)

def read (hd : 0 < d) (j : ℕ) (x : S) :=
  ∑ i : Fin d, (q.seed ^ j) ^ i.val * q.vane hd x i

lemma read_cell (hd : 0 < d) {x : S} (h : x ∈ q.field d) (j : ℕ) :
    q.read hd j x ∈ q.field 1 := by
  apply Subfield.sum_mem; intro i _
  exact Subfield.mul_mem _ (Subfield.pow_mem _ (Subfield.pow_mem _ (q.gen_mem _) _) _)
    (q.trace_fixed (Subfield.mul_mem _ (Subfield.pow_mem _ (q.gen_mem _) _) h))

end Pace

end Erdos749.Coral
