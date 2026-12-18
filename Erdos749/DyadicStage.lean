import Erdos749.DyadicSeries
import Erdos749.CubeReuse

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Dyadic
open Erdos749.Cube

open Erdos749.Projection
variable {x : ℕ → ℕ} {S T : Finset ℕ} {a b i j m n : ℕ}

/-!
A schedule for adjoining primes. A support may use index i at time
i+1 if its prefix was already available at some time m with enough
growth to pay for x i. Every eligible support survives forever.
-/

def Ready (x : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  ∀ i ∈ S, ∃ m ≤ i, 2^m*x i ≤ 2^(i+1) ∧ ∀ j ∈ S, j < i → j < m

def stage (x : ℕ → ℕ) (n : ℕ) := (range n).powerset.filter (Ready x)

lemma mem_stage : S ∈ stage x n ↔ S ⊆ range n ∧ Ready x S := by simp [stage]

lemma stage_mono (h : m ≤ n) : stage x m ⊆ stage x n := by
  intro S hs
  obtain ⟨hl,hh⟩ := mem_stage.mp hs
  exact mem_stage.mpr ⟨hl.trans (range_mono h),hh⟩

lemma stage_empty (x : ℕ → ℕ) (n : ℕ) : ∅ ∈ stage x n := by
  simp [stage,Ready]

lemma schedule (hs : S ∈ stage x m) (hm : m ≤ i) (hp : 2^m*x i ≤ 2^(i+1)) :
    insert i S ∈ stage x (i+1) := by
  obtain ⟨hl,hr⟩ := mem_stage.mp hs
  have hh (j) (hj : j ∈ S) : j < m := mem_range.mp (hl hj)
  refine mem_stage.mpr ⟨insert_subset (mem_range.mpr (by omega)) (hl.trans (range_mono (by omega))),?_⟩
  intro j hj
  rcases mem_insert.mp hj with rfl|hj
  · refine ⟨m,hm,hp,?_⟩
    intro k hk hk'
    exact hh _ ((mem_insert.mp hk).resolve_left hk'.ne)
  · obtain ⟨l,h₁,h₂,h₃⟩ := hr _ hj
    refine ⟨l,h₁,h₂,?_⟩
    intro k hk hk'
    exact h₃ _ ((mem_insert.mp hk).resolve_left (by have := hh j hj; omega)) hk'

lemma recent (hs : S ∈ stage x (n+1)) (hi : n ∈ S) :
    ∃ m ≤ n, 2^m*x n ≤ 2^(n+1) ∧ S.erase n ∈ stage x m := by
  obtain ⟨hl,hr⟩ := mem_stage.mp hs
  obtain ⟨m,hm,hp,hj⟩ := hr _ hi
  refine ⟨m,hm,hp,mem_stage.mpr ⟨?_,?_⟩⟩
  · intro j h
    obtain ⟨hne,h⟩ := mem_erase.mp h
    exact mem_range.mpr (hj _ h (by have := mem_range.mp (hl h); omega))
  · intro j h
    obtain ⟨m',hm',hp',hj'⟩ := hr _ (mem_of_mem_erase h)
    exact ⟨m',hm',hp',fun k hk => hj' k (mem_of_mem_erase hk)⟩

lemma older (hs : S ∈ stage x (n+1)) (hi : n ∉ S) : S ∈ stage x n := by
  obtain ⟨hl,hr⟩ := mem_stage.mp hs
  refine mem_stage.mpr ⟨?_,hr⟩
  intro i h
  have := mem_range.mp (hl h)
  exact mem_range.mpr (by have : i ≠ n := fun he => hi (he ▸ h); omega)

lemma stage_height (hs : S ∈ stage x n) : ∏ i ∈ S, x i ≤ 2^n := by
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    cases n with
    | zero =>
      have he := (mem_stage.mp hs).1
      simp only [range_zero,subset_empty] at he
      simp [he]
    | succ n =>
      by_cases hi : n ∈ S
      · obtain ⟨m,hm,hp,hs'⟩ := recent hs hi
        rw [← mul_prod_erase _ _ hi,mul_comm]
        exact (Nat.mul_le_mul_right _ (ih _ (by omega) hs')).trans hp
      · exact (ih n (by omega) (older hs hi)).trans (Nat.pow_le_pow_right (by decide) (by omega))

end Erdos749.Dyadic
