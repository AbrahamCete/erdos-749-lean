import Erdos749.SoundFull

/-! Old full levels meet the next physical levels via the mixed
packet estimate, a constant auxiliary count, and a suffix test. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Polynomial
variable {e h p q t u v w a b : ℕ}
variable {B C D : Base e}
variable {W : High} {R i j l : ℕ} {S : WordSet (Tags e)}
variable {V V' : Key e R} {A : Finset (ZMod R)} {σ τ : ℕ → ZMod R}
    {x y z c n k m u' w' : ℕ}

namespace Key


def stops (V V' : Key e R) (A : Finset (ZMod R)) (σ τ : ℕ → ZMod R) (p t : ℕ) :=
  (V'.low A τ).filter fun a =>
    V'.word a = p ∧ (t:ZMod R)-a-σ (turn V.B.n t (p%V.B.n)) ∈ A

lemma stops_bound (hA : Trellis.Bound A A c) (V V' : Key e R) (σ τ : ℕ → ZMod R) (p t : ℕ) :
    #(V.stops V' A σ τ p t) ≤ c := by
  refine le_trans ?_ (hA ((t:ZMod R)-τ p-σ (turn V.B.n t (p%V.B.n))))
  refine card_le_card_of_injOn (fun a : ℕ => (a:ZMod R)-τ p) ?_ ?_
  · intro a ha
    obtain ⟨hl,hu,hh⟩ := mem_filter.mp ha
    refine Trellis.mem_meet.mpr ⟨by rw [← hu]; exact (low_spec hl).2,?_⟩
    change (t:ZMod R) - τ p - σ (turn V.B.n t (p%V.B.n)) - ((a:ZMod R)-τ p) ∈ A
    convert hh using 1
    abel
  · intro a ha b hb he
    obtain ⟨ha,hu,_⟩ := mem_filter.mp ha
    obtain ⟨hb,hv,_⟩ := mem_filter.mp hb
    exact low_unique ha hb (hu.trans hv.symm) (sub_left_injective he)

lemma small_remainder (h : x+p ≡ t [MOD m]) (hm : 0 < m) :
    turn m t (p%m) = x%m :=
  (turn_iff (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) t).mpr
    (((Nat.mod_modEq p m).add (Nat.mod_modEq x m)).trans (by rwa [add_comm]))

lemma stopping (he : V.C=V'.B) (ht : x+y=t)
    (r : V'.Slip A τ S u w x a b z k) {a' b' z' k' : ℕ}
    (l : V.Slip A σ S V.h v y a' b' z' k') :
    a ∈ V.stops V' A σ τ (x%V'.B.n) t := by
  have hh : y + x%V'.B.n ≡ t [MOD V.B.n] := by
    have hu := (Nat.mod_modEq x V'.B.n).of_dvd
      (show V.B.n ∣ V'.B.n by rw [← he]; exact V.step.low.dvd)
    exact (hu.add_left y).trans (by rw [add_comm,ht])
  refine mem_filter.mpr ⟨r.low,r.low_mod.symm,?_⟩
  rw [small_remainder hh V.B.pos,← ht,Nat.cast_add,
    (ZMod.natCast_eq_natCast_iff ..).mpr (r.cash_mod.of_mul_left _),add_sub_cancel_left]
  exact l.aux

lemma preceding (he : V.C=V'.B) (hx : x ∈ V'.shell A τ S u w)
    (hy : y ∈ V.pad A σ S (amp e)) (ht : x+y=t) :
    ∃ p ∈ V.front S t, ∃ a ∈ V.stops V' A σ τ p t, ∃ v ∈ range (amp e),
      V'.lifted S u v (V'.indexOf a) (V'.zed a) V'.ℓ a t x := by
  obtain ⟨v,hv,hy⟩ := mem_biUnion.mp hy
  obtain ⟨a,b,z,k,r⟩ := receipt hx
  obtain ⟨a',b',z',k',l⟩ := receipt hy
  have hp : x%V'.B.n ∈ V.C.A := by rw [he]; exact r.word
  have hh : y+x%V'.B.n ≡ t [MOD V.C.n] := by
    rw [he]
    exact ((Nat.mod_modEq x _).add_left y).trans (by rw [add_comm,ht])
  have hr : V.trunk=V'.ℓ := by rw [trunk,V.multiplier,he]
  refine ⟨_,on_front hy hp hh,a,stopping he ht r l,v,hv,_,_,V.stem a' b',r.eq,
    hr ▸ stem_lt l.low b',?_,r.low_coin k' (mem_Icc.mp l.lift).2 l.hem⟩
  rw [← hr,← l.full,ht]

def neighborPrice (e c : ℕ) := (2^(budget e)*roundPrice e)*(c*(amp e*duoPrice e))

theorem neighbor (s : V.Drawn S) (s' : V'.Drawn S) (hA : Trellis.Bound A A c)
    (he : V.C=V'.B) (hu : V'.Slot u w) (σ τ : ℕ → ZMod R) (t : ℕ) :
    Costs (PairAt (V'.shell A τ S u w) (V.pad A σ S (amp e)) t) (neighborPrice e c) := by
  let L (a v : ℕ) := V'.lifted S u v (V'.indexOf a) (V'.zed a) V'.ℓ a t
  refine Costs.weaken (Costs.uniform (V.front S t)
    (fun p x => ∃ a ∈ V.stops V' A σ τ p t, ∃ v ∈ range (amp e), L a v x) ?_ ?_)
    (Nat.mul_le_mul_right (c*(amp e*duoPrice e)) (front_limit s t))
  · rintro x ⟨hx,y,hy,ht⟩
    exact preceding he hx hy ht
  · intro p _
    refine Costs.weaken (Costs.uniform _ (fun a x => ∃ v ∈ range (amp e), L a v x)
       (fun _ hx => hx) ?_) (Nat.mul_le_mul_right _ (stops_bound hA V V' σ τ p t))
    intro a ha
    have hl := (mem_filter.mp ha).1
    refine Costs.weaken (Costs.uniform (range (amp e)) (L a) (fun _ hx => hx) ?_)
      (Nat.mul_le_mul_right (duoPrice e) (card_range _).le)
    intro v hv
    have hm := mem_range.mp hv
    exact lifted_price s' (index_ok hl) hu.high (hm.le.trans hu.start) hm (V'.zed_lt _)
      (mem_range.mp (V'.low_inside _ _ hl)) t

end Key

end Erdos749.Sound
