import Erdos749.Setup
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

open scoped Pointwise
open Submodule Module
variable {K ι X : Type} [Field K] [Fintype ι]

/-- A pencil of spanning lists loses rank at only finitely many slopes.
The list need not be independent, nor the ambient space finite-dimensional. -/
theorem pencil {V : Type} [AddCommGroup V] [Module K V]
    (f g : ι → V) (hg : ∀ i, g i ∈ span K (Set.range f)) :
    ∃ B : Finset K, B.card ≤ Fintype.card ι ∧
      ∀ a ∉ B, span K (Set.range f) ≤ span K (Set.range fun i => f i + a • g i) := by
  simp_rw [← Fintype.range_linearCombination, LinearMap.mem_range] at hg
  choose c hc using hg
  let A := Fintype.linearCombination K c
  refine ⟨A.charpoly.roots.toFinset.image (fun t => -t⁻¹), ?_, ?_⟩
  · apply card_image_le.trans
    apply (Multiset.toFinset_card_le _).trans
    simpa [LinearMap.charpoly_natDegree, finrank_pi] using Polynomial.card_roots' A.charpoly
  intro a ha
  have sur : Function.Surjective ⇑(LinearMap.id + a • A : Module.End K (ι → K)) := by
    apply LinearMap.surjective_of_injective
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    change x + a • A x = 0 at hx
    by_cases h : a = 0
    · simpa [h] using hx
    by_contra hn
    have eig : Module.End.HasEigenvector A (-a⁻¹) x := by
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hn⟩
      have hh := congrArg (fun y => a⁻¹ • y) (eq_neg_of_add_eq_zero_right hx)
      simpa [inv_smul_smul₀ h] using hh
    apply ha
    refine mem_image.mpr ⟨-a⁻¹, ?_, by simp⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots A.charpoly_monic.ne_zero,
      ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
    exact Module.End.hasEigenvalue_of_hasEigenvector eig
  rw [← Fintype.range_linearCombination]
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, rfl⟩ := sur x
  apply (mem_span_range_iff_exists_fun K).mpr
  refine ⟨y, ?_⟩
  change _ = Fintype.linearCombination K f (y + a • (∑ i, y i • c i))
  rw [map_add, map_smul, map_sum, Fintype.linearCombination_apply, Finset.smul_sum]
  simp_rw [map_smul, hc, smul_add, sum_add_distrib, smul_comm a]

end Erdos749.Orchard
