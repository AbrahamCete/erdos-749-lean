import Erdos749.ShoalCover

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Shoal
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

open Page (Covers flex)

/-- A different body branch is allowed for each front layer. No whole-word phases. -/
abbrev Plate (n : ℕ) := Cells (lane n) (copies n)
abbrev Fleet := ∀ n : ℕ, Plate n

abbrev stamp (P : Plate n) : Packet (lane n) (copies n) := Packet.mk P (fun _ => 0)
def launch (P : Plate n) : Family (Word n) (copies n) :=
  fun i => (lane n).deck (P i) (sheet n i)
def store (P : Plate n) := gather (launch P)
def nap (n : ℕ) : Plate n := fun _ => ∅

variable {P : Plate n} {iₙ : Mark n}

lemma store_mem {x : Word n} : x ∈ store P ↔ ∃ i, x ∈ launch P i := by
  simp [store, gather]

lemma ticket (h : (x:Word n) ∈ launch P iₙ) :
    (iₙ, (lane n).front x) ∈ (stamp P).tickets :=
  Keel.bare_ticket (D := lane n) (F := P) (i := iₙ) (S := sheet n iₙ) h

lemma middle (h : (x:Word n) ∈ launch P iₙ) : (lane n).body x ∈ sheet n iₙ := by
  rw [← (lane n).body_eq (ZMod.natCast_zmod_val (x:Word n))]
  exact ((lane n).mem_deck.mp h).2

lemma store_complete (h : Mature n) (S : Mark n → Finset (Word (lane n).width))
    (hc : ∀ i j, Covers (S i) (S j)) :
    Covers (store (n := n) (flex (lane n).a ∘ S)) (store (n := n) (flex (lane n).a ∘ S)) := by
  intro z
  obtain ⟨i,j,x,hx,y,hy,he⟩ := dressed h S hc z
  refine ⟨x, ?_, y, ?_, he⟩
  · rw [store_mem]
    exact ⟨i,hx⟩
  · rw [store_mem]
    exact ⟨j,hy⟩

lemma store_bound (h : Mature n) (hc : ∀ i j, Bound (P i) (P j) C) :
    Bound (store P) (store P) (2*copies n*(2*copies n*(8*C*purse n))) :=
  mixed_self _ (fun i j => (lane n).deck_bound (hc i j) (self_cap h i j))

@[simp] lemma nap_empty : store (nap n) = ∅ := by
  ext x
  simp [store_mem, launch, nap, Lane.deck]

@[simp] lemma nap_tickets : (stamp (nap n)).tickets = ∅ := by
  ext x
  simp [Packet.tickets, stamp, nap]

end Erdos749.Shoal
