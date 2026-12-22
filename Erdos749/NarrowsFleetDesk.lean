import Erdos749.NarrowsCompare

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Narrows
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

abbrev Plate (n : ℕ) := Cells (desk n) (copies n)
abbrev Fleet := ∀ n : ℕ, Plate n

def chart (n : ℕ) : Table n :=
  if hn : Mature n then (reserve_both hn).choose else fun _ _ => 0

lemma chart_fair (hn : Mature n) : Fair (chart n) := by
  rw [chart,dite_eq_left hn]
  exact (reserve_both hn).choose_spec.1

lemma chart_covered (hn : Mature n) : chart n ∉ Estuary.failures hn := by
  rw [chart,dite_eq_left hn]
  exact (reserve_both hn).choose_spec.2

abbrev stamp (P : Plate n) : Packet (desk n) (copies n) := Packet.mk P (fun _ => 0)
def launch (P : Plate n) : Family (Word n) (copies n) :=
  fun i => univ.filter fun x : Word n => face n x.val ∈ P i ∧ Seen (chart n) i x.val
def store (P : Plate n) := gather (launch P)
def nap (n : ℕ) : Plate n := fun _ => ∅

variable {P : Plate n} {R : Plate l} {F : Fleet}
  {U V : Word n} {iₙ uₙ : Mark n} {jₗ vₗ : Mark l} {Y Z : Finset ℕ}
  {A : Set ℕ}
open Jetty (sum_val)


lemma store_mem {x : Word n} : x ∈ store P ↔ ∃ i, x ∈ launch P i := by
  simp [store, gather]

lemma launch_mem {x : Word n} :
    x ∈ launch P iₙ ↔ face n x.val ∈ P iₙ ∧ Seen (chart n) iₙ x.val := by simp [launch]

lemma face_mem (hn : Mature n) (h : (x:Word n) ∈ launch P iₙ) : face n x ∈ P iₙ := by
  rw [← face_cast hn (ZMod.natCast_zmod_val (x:Word n))]
  exact (launch_mem.mp h).1

lemma middle (hn : Mature n) (h : (x:Word n) ∈ launch P iₙ) : Seen (chart n) iₙ x :=
  (launch_mem.mp h).2.cast hn (ZMod.natCast_zmod_val _)

lemma ticket_of {v : Face n} (h : v ∈ P iₙ) : (iₙ,v) ∈ (stamp P).tickets := by
  let D := desk n
  let x := D.splice v 0
  have hh : (x.val:Word n) ∈ D.deck (P iₙ) univ := by
    rw [ZMod.natCast_zmod_val,D.mem_deck]
    exact ⟨by rw [show x = D.splice v 0 from rfl, D.splice_front];exact h,mem_univ _⟩
  have he := Keel.bare_ticket (D:=D) (F:=P) (i:=iₙ) hh
  rw [show x = D.splice v 0 from rfl,D.splice_front] at he
  exact he

lemma ticket (hn : Mature n) (h : (x:Word n) ∈ launch P iₙ) :
    (iₙ,face n x) ∈ (stamp P).tickets := ticket_of (face_mem hn h)

@[simp] lemma nap_empty : store (nap n) = ∅ := by
  ext x
  simp [store_mem,launch,nap]

@[simp] lemma nap_tickets : (stamp (nap n)).tickets = ∅ := by
  ext x
  simp [Packet.tickets,stamp,nap]

end Erdos749.Narrows
