import Erdos749.BranchDensity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Nat.Factorization.Basic

open Finset Real Filter Module Erdos749.Packets Erdos749.Projection AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Affine

variable {p a b k u r D R H N : ℕ} {S T : Finset ℕ} {θ ε ρ : ℝ}

/-!
Small rational slopes will be counted by projecting valuation profiles
to a carefully chosen set of prime coordinates. Its size is at most the
rank, even when the primes occurring in the generators are unrestricted.
-/

abbrev Profile := ℕ → ℚ
abbrev Space := Submodule ℚ Profile

lemma coordinates (W : Space) [FiniteDimensional ℚ W] :
    ∃ S : Finset ℕ, S.card ≤ finrank ℚ W ∧
      ∀ f ∈ W, (∀ i ∈ S, f i = 0) → f = 0 := by
  by_cases h : ∀ f ∈ W, f = 0
  · exact ⟨∅,by simp,fun f hf _ => h f hf⟩
  push Not at h
  obtain ⟨f,hf,h⟩ := h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  let W' := W ⊓ LinearMap.ker (LinearMap.proj i : Profile →ₗ[ℚ] ℚ)
  have hl : W' < W := by
    refine lt_of_le_not_ge inf_le_left (fun e => hi ?_)
    exact LinearMap.mem_ker.mp (show f ∈ LinearMap.ker
      (LinearMap.proj i : Profile →ₗ[ℚ] ℚ) from (e hf).2)
  have := Submodule.finiteDimensional_of_le hl.le
  have hh := Submodule.finrank_lt_finrank_of_lt hl
  obtain ⟨S,hs,hu⟩ := coordinates W'
  refine ⟨insert i S,(card_insert_le _ _).trans (by omega),?_⟩
  intro g hg he
  exact hu g ⟨hg,LinearMap.mem_ker.mpr (he i (mem_insert_self _ _))⟩
    (fun j hj => he j (mem_insert_of_mem hj))
termination_by finrank ℚ W

def hull (V : Finset Profile) : Space := Submodule.span ℚ (↑V : Set Profile)

lemma separates (V : Finset Profile) :
    ∃ S : Finset ℕ, S.card ≤ V.card ∧
      ∀ f ∈ hull V, ∀ g ∈ hull V, (∀ i ∈ S, f i = g i) → f = g := by
  have : FiniteDimensional ℚ (hull V) := FiniteDimensional.span_of_finite ℚ V.finite_toSet
  have hv : finrank ℚ (hull V) ≤ V.card := by
    have h := finrank_span_le_card (R := ℚ) (↑V : Set Profile)
    exact h.trans_eq (by simp)
  obtain ⟨S,hs,he⟩ := coordinates (hull V)
  refine ⟨S,hs.trans hv,?_⟩
  intro f hf g hg hh
  exact sub_eq_zero.mp (he (f-g) ((hull V).sub_mem hf hg)
    (fun i hi => sub_eq_zero.mpr (hh i hi)))

end Erdos749.Affine
