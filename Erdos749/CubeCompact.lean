import Erdos749.CubePrefix

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Cube

/-!
Pass from simultaneous avoidance in finite dimension to one infinite
sequence. The product of discrete finite pools is compact. Its closed
constraints depend only on finitely many coordinates.
-/

variable {P : ℕ → Finset ℕ}

lemma good_closed (P : ℕ → Finset ℕ) (n : ℕ) : IsClosed (good P n) := by
  unfold good
  rw [Set.ofPred_forall]
  refine isClosed_iInter ?_
  intro A
  let f := fun x : Choice P => fun i : Fin 4 => mult x (A i)
  have hc : Continuous f := by
    refine continuous_pi fun i => continuous_finsetProd _ ?_
    intro j _
    exact continuous_subtype_val.comp (continuous_apply j)
  let S : Set (Fin 4 → ℕ) := {u | (∀ j, A j ⊆ range n) →
    u 0+u 1=u 2+u 3 → u 0=u 2 ∨ u 0=u 3}
  exact (isClosed_discrete S).preimage hc

def Sidon (A : Set ℕ) :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b=c+d → a=c ∨ a=d

def products (x : ℕ → ℕ) := Set.range fun S : Finset ℕ => ∏ i ∈ S, x i

theorem cube_selection (hp : Pools P) (hb : ∀ i, toll i ^ 16 ≤ (P i).card) :
    ∃ x : ℕ → ℕ, (∀ i, x i ∈ P i) ∧ Sidon (products x) := by
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (good P)
    (good_decreasing _) (good_nonempty hp hb) (good_closed P 0).isCompact (good_closed _)
  refine ⟨fun i => (x i).val,fun i => (x i).property,?_⟩
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ _ ⟨c,rfl⟩ _ ⟨d,rfl⟩ he
  let S := ![a,b,c,d]
  obtain ⟨n,hn⟩ := exists_nat_subset_range (univ.biUnion S)
  exact (Set.mem_iInter.mp hx n) S (fun j => fun i hi =>
    hn (mem_biUnion.mpr ⟨j,mem_univ _,hi⟩)) he

end Erdos749.Cube
