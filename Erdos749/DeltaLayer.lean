import Erdos749.DeltaRadix

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Delta
open Orchard
open Trellis (mixed Bound meet mem_meet)
open Page (Covers)

variable {p n m q k d r i j N M : ℕ} [Fact p.Prime]

/-! Each high fibre can be chosen independently, as long as
the required pairwise estimates hold for all low pairs. -/

variable [NeZero M] [NeZero N]
variable {A B : Finset (ZMod M)} {U V : ZMod M → Finset (ZMod N)}
variable {z : ZMod (M*N)} {x : ZMod M} {u : ZMod N}

def layer (A : Finset (ZMod M)) (U : ZMod M → Finset (ZMod N)) :
    Finset (ZMod (M*N)) := A.biUnion fun x => (U x).image (join x)

omit [NeZero M] [NeZero N] in
lemma in_layer : z ∈ layer A U ↔ ∃ x ∈ A, ∃ u ∈ U x, join x u = z := by
  simp only [layer,mem_biUnion,mem_image]

lemma layer_size : (layer A U).card = ∑ x ∈ A, (U x).card := by
  rw [layer,card_biUnion]
  · apply sum_congr rfl
    intro x _
    exact card_image_of_injective _ (fun _ _ h => (join_inj h).2)
  intro x _ y _ hne
  apply disjoint_left.mpr
  intro t ht hs
  obtain ⟨u,_,rfl⟩ := mem_image.mp ht
  obtain ⟨v,_,he⟩ := mem_image.mp hs
  exact hne (join_inj he).1.symm

lemma layer_budget (h : ∀ x ∈ A, (U x).card ≤ k) :
    (layer A U).card ≤ A.card*k := by
  rw [layer_size]
  simpa using sum_le_sum h

def aim (z : ZMod (M*N)) (x : ZMod M) :=
  high M N (z-x.val-(low M N z-x).val)

lemma slice (z : ZMod (M*N)) :
    meet (layer A U) (layer B V) z ⊆
      (meet A B (low M N z)).biUnion fun x =>
        (meet (U x) (V (low M N z-x)) (aim z x)).image (join x) := by
  intro t ht
  obtain ⟨hl,hr⟩ := mem_meet.mp ht
  obtain ⟨x,hx,u,hu,rfl⟩ := in_layer.mp hl
  obtain ⟨y,hy,v,hv,he⟩ := in_layer.mp hr
  have hh : join x u + join y v = z := by rw [he,add_sub_cancel]
  have hw : x+y = low M N z := by rw [← hh,map_add,low_join,low_join]
  have hf := (join_eq hw).mp hh
  have hy' : low M N z - x = y := by rw [← hw,add_sub_cancel_left]
  refine mem_biUnion.mpr ⟨x,mem_meet.mpr ⟨hx,hy'.symm ▸ hy⟩,
    mem_image.mpr ⟨u,mem_meet.mpr ⟨hu,?_⟩,rfl⟩⟩
  rw [aim,hy',← hf,add_sub_cancel_left]; exact hv

lemma layer_bound (h : Bound A B k) (hh : ∀ x ∈ A, ∀ y ∈ B, Bound (U x) (V y) d) :
    Bound (layer A U) (layer B V) (k*d) := by
  intro z
  refine le_trans (card_le_card (slice z)) (card_biUnion_le.trans ?_)
  refine le_trans ?_ (Nat.mul_le_mul_right d (h (low M N z)))
  rw [mixed,← smul_eq_mul (meet A B (low M N z)).card d,← sum_const]
  apply sum_le_sum
  intro x hx
  obtain ⟨hl,hr⟩ := mem_meet.mp hx
  exact card_image_le.trans (hh x hl _ hr _)

lemma layer_cover (h : Covers A B) (hh : ∀ x ∈ A, ∀ y ∈ B, Covers (U x) (V y)) :
    Covers (layer A U) (layer B V) := by
  intro z
  obtain ⟨x,hx,y,hy,he⟩ := h (low M N z)
  obtain ⟨u,hu,v,hv,hf⟩ := hh x hx y hy (high M N (z-x.val-y.val))
  exact ⟨_,in_layer.mpr ⟨x,hx,u,hu,rfl⟩,_,in_layer.mpr ⟨y,hy,v,hv,rfl⟩,(join_eq he).mpr hf⟩

end Erdos749.Delta
