import Erdos749.CoupledCoordinates

open Finset Real Erdos749.Tagged Erdos749.Tagged.Scheme
open scoped Classical
noncomputable section
namespace Erdos749.Coupled.Plan

variable (P : Plan) {k l N p a : ℕ} {F : P.s.Batch k l}

lemma shift_inj {d c : P.Assignment} (he : P.point d k p a = P.point c k p a) (i : Fin k) :
    d (k,p,i) = c (k,p,i) := by
  have hh := congrArg (fun z => P.s.bit z i) he
  rw [P.bit_point _ _ _ _ _ i.isLt,P.bit_point _ _ _ _ _ i.isLt] at hh
  exact Fin.ext (Nat.add_right_cancel hh)

lemma read_shift {d c : P.Assignment} {b : P.Aux k l}
    (hd : P.Realizes d F b) (hc : P.Realizes c F b) (i : P.Pin k l) :
    d (P.whereAt F i) = c (P.whereAt F i) := by
  rcases i with ⟨j,r⟩|⟨j,r⟩
  · exact P.shift_inj ((hd.1 j).trans (hc.1 j).symm) r
  · exact P.shift_inj ((hd.2 j).trans (hc.2 j).symm) r

def pinned (N : ℕ) (F : P.s.Batch k l) (b : P.Aux k l) :=
  (univ : Finset (P.Schedule N)).filter fun d => P.Realizes (P.fill d) F b

def Compatible (d : P.Assignment) (F : P.s.Batch k l) :=
  ∃ b ∈ P.classes k l, P.Realizes d F b

lemma pin_bound (hl : l < k) (hN : k ≤ N) (hc : P.Separated F)
    (hm : ∀ j, F j ∈ P.s.links k l) (b : P.Aux k l) :
    (P.pinned N F b).card * P.u.D^(P.pinsLength k l) ≤ Fintype.card (P.Schedule N) := by
  have hs := P.slot hl hN hm
  let f (i) : ↥(P.s.slots N) := ⟨P.whereAt F i,hs i⟩
  have hi : Function.Injective f :=
    fun _ _ he => P.whereAt_inj hl hc (congrArg Subtype.val he)
  rw [← P.pin_count]
  conv_lhs => rhs; lhs; rw [← Fintype.card_fin P.u.D]
  apply pins _ hi
  intro d hd c hu i
  have hh := P.read_shift (mem_filter.mp hd).2 (mem_filter.mp hu).2 i
  simpa only [fill,dite_eq_left (hs i)] using hh

lemma assignment_cost (hl : l < k) (hN : k ≤ N) (hc : P.Separated F)
    (hm : ∀ j, F j ∈ P.s.links k l) :
    ((univ : Finset (P.Schedule N)).filter fun d => P.Compatible (P.fill d) F).card *
      P.u.D^(P.pinsLength k l) ≤ 2^(P.u.e*P.pinsLength k l) * Fintype.card (P.Schedule N) := by
  have he : ((univ : Finset (P.Schedule N)).filter fun d => P.Compatible (P.fill d) F) ⊆
      (P.classes k l).biUnion (P.pinned N F) := by
    intro d hd
    obtain ⟨b,hb,hr⟩ := (mem_filter.mp hd).2
    exact mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨mem_univ _,hr⟩⟩
  apply le_trans (Nat.mul_le_mul_right _ ((card_le_card he).trans card_biUnion_le))
  rw [Finset.sum_mul]
  apply le_trans (sum_le_sum (fun b _ => P.pin_bound hl hN hc hm b))
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (P.classes_card k l)

end Erdos749.Coupled.Plan
