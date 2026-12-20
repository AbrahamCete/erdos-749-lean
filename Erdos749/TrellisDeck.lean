import Erdos749.TrellisLast
import Erdos749.TrellisTransport

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis


open Function Submodule Module

abbrev Top (K : Type) := Plane K 750 × Plane K 625
abbrev Deck (K : Type) := Top K × Plane K 1125
abbrev Draw (K : Type) := Top K → Plane K 1125

variable {K : Type} [Field K] [Fintype K] {p : ℕ}

lemma top_card (K : Type) [Field K] [Fintype K] :
    Fintype.card (Top K) = Fintype.card K ^ 2750 := by
  unfold Top
  rw [Fintype.card_prod, plane_card, plane_card, ← pow_add]

lemma deck_card (K : Type) [Field K] [Fintype K] :
    Fintype.card (Deck K) = Fintype.card K ^ 5000 := by
  unfold Deck
  rw [Fintype.card_prod, top_card, plane_card, ← pow_add]

structure Loom (K : Type) [Field K] where
  G : Deck K ≃ₗ[K] Deck K
  w : Plane K 750 → Plane K 625

namespace Loom

def coarse (L : Loom K) : Finset (Top K) :=
  attachRows (graph K 750) (graph K 625) L.w

def layer (L : Loom K) (z : Draw K) : Finset (Deck K) :=
  returnSet L.G (attachRows L.coarse (graph K 1125) z)

theorem card (L : Loom K) (z : Draw K) :
    (L.layer z).card = Fintype.card K ^ 2500 := by
  rw [layer, card_returnSet, rows_card, coarse, rows_card, graph_card,
    graph_card, graph_card, ← pow_add, ← pow_add]

theorem cap (L : Loom K) (h2 : (2 : K) ≠ 0) (z z' : Draw K) :
    Bound (L.layer z) (L.layer z') (limit 750 * limit 625 * limit 1125) :=
  (((graph_bound h2 750).rows (graph_bound h2 625) L.w L.w).rows
    (graph_bound h2 1125) z z').transport L.G

def Good (L : Loom K) (p : ℕ) (s : Finset (Deck K)) : Prop :=
  ∀ t : Deck K, Light (fun z : Draw K => (mixed s (L.layer z) t : ℝ))
    (limit 1125) (rate p s)

lemma change_fintype {Ω : Type} {i j : Fintype Ω} {X : Ω → ℝ} {a b : ℝ}
    (h : @Light Ω i X b a) : @Light Ω j X b a := by
  rwa [Subsingleton.elim j i]

theorem light (L : Loom K) (hp : 0 < p) (hK : Fintype.card K = p)
    (s : Finset (Deck K))
    (hf : ∀ a, finrank K (span K
      (cell s (fun x => (L.G x).1) a : Set (Deck K))) ≤ 1125)
    (ht : ∀ t, narrow p s (fun x => (L.G x).1) L.coarse t) :
    L.Good p s := by
  intro t
  let H := (LinearMap.snd K (Top K) (Plane K 1125)).comp L.G.toLinearMap
  have hh := last_light (D := L.coarse) (F := fun x => (L.G x).1) hp hK
    H (fun x y he => L.G.injective he) hf (L.G t) (ht _)
  simp only [layer, mixed_return]
  have he : (fun x => ((L.G x).1, H x)) = (L.G : Deck K → Deck K) := by
    funext; rfl
  rw [he] at hh
  exact change_fintype hh

end Loom

end Erdos749.Trellis
