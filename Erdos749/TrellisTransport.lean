import Erdos749.TrellisReflect

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis


open Function
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k d : ℕ}

def returnSet (G : V ≃ₗ[K] W) (D : Finset W) := D.map G.symm.toEmbedding

@[simp] lemma mem_returnSet {G : V ≃ₗ[K] W} {D : Finset W} {x : V} :
    x ∈ returnSet G D ↔ G x ∈ D := by
  rw [returnSet, Finset.mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa
  · exact fun h => ⟨_, h, G.symm_apply_apply _⟩

@[simp] lemma card_returnSet (G : V ≃ₗ[K] W) (D : Finset W) :
    (returnSet G D).card = D.card := card_map _

lemma Bound.transport (G : V ≃ₗ[K] W) {D E : Finset W} (h : Bound D E k) :
    Bound (returnSet G D) (returnSet G E) k := by
  intro z
  refine le_trans ?_ (h (G z))
  apply card_le_card_of_injOn G
  · intro x hx
    simpa only [Finset.mem_coe, mem_meet, mem_returnSet, map_sub] using hx
  · exact G.injective.injOn

lemma mixed_return (G : V ≃ₗ[K] W) (s : Finset V) (D : Finset W) (t : V) :
    (mixed s (returnSet G D) t : ℝ) = hits s (back G (G t)) D := by
  rw [mixed, meet, ← tick_total, hits]
  apply sum_congr rfl
  intro x _
  simp only [mem_returnSet, map_sub, back]

lemma graph_bound [Fintype K] (h2 : (2 : K) ≠ 0) (d : ℕ) :
    Bound (graph K d) (graph K d) (limit d) := by
  intro t
  refine le_trans ?_ (graph_sum h2 t)
  exact card_le_card (by intro x; simp)

end Erdos749.Trellis
