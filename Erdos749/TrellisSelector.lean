import Erdos749.TrellisDeck

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis

open scoped BigOperators
open Function
variable {K : Type} [Field K] [Fintype K] {p : ℕ} {A B : Finset (Finset (Deck K))}

theorem prepare (hp : 9 ≤ p) (hK : Fintype.card K = p) (h : Lists p A B) :
    ∃ L : Loom K, ∀ s ∈ A ∪ B, L.Good p s := by
  let J := LinearMap.fst K (Top K) (Plane K 1125)
  let L := (LinearMap.fst K (Plane K 750) (Plane K 625)).comp J
  have hJ : Surjective J := fun x => ⟨(x,0),rfl⟩
  have hL : Surjective L := fun x => ⟨((x,0),0),rfl⟩
  have ha : Fintype.card (Plane K 750) = p^1500 := by rw [plane_card, hK]
  have hb : Fintype.card (Plane K 625) = p^1250 := by rw [plane_card, hK]
  have hj : Fintype.card (Top K) = p^2750 := by rw [top_card, hK]
  obtain ⟨G, hG⟩ := spread hp hK L hL ha J hJ hj h
  have hD : (graph K 750).card ≤ p^750 := by rw [graph_card, hK]
  have hT : (graph K 625).card = p^625 := by rw [graph_card, hK]
  have hp2 := le_trans (by decide : 2 ≤ 9) hp
  obtain ⟨w, hw⟩ := middle hp ha hb hD hT _ (h.total hp2)
    (F := L ∘ G) (fun s hs => (hG s hs).first)
    (fun s hs => (hG s hs).row) (fun x => (G x).1.2)
  refine ⟨⟨G,w⟩, ?_⟩
  intro s hs
  exact Loom.light _ (le_trans (by decide : 1 ≤ 9) hp) hK s (hG s hs).last (hw s hs)

/-- For arbitrary old sets, a common family of square-root-sized layers.
The cap between any two layers is absolute. For each translated reflection
of each old set the new count has a uniform bounded-row exponential moment. -/
theorem selector (hp : 9 ≤ p) (hK : Fintype.card K = p) (h2 : (2 : K) ≠ 0)
    (h : Lists p A B) :
    ∃ f : Draw K → Finset (Deck K),
      (∀ w, (f w).card = p^2500) ∧
      (∀ w w', Bound (f w) (f w') (limit 750 * limit 625 * limit 1125)) ∧
      (∀ s ∈ A ∪ B, ∀ t, Light (fun w => (mixed s (f w) t : ℝ))
        (limit 1125) (6 * max (1/(p : ℝ)) (s.card / (p : ℝ)^2500))) := by
  obtain ⟨L, hL⟩ := prepare hp hK h
  refine ⟨L.layer, fun w => (L.card w).trans (congrArg (· ^ 2500) hK), L.cap h2, ?_⟩
  intro s hs t
  rw [← rate_eq (le_trans (by decide : 1 ≤ 9) hp)]
  exact hL _ hs t

end Erdos749.Trellis
