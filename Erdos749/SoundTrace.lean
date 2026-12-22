import Erdos749.SoundLag

/-! A trace contains all old integers still eligible *before* exposing
the new shift. This definition uses a genuine integer subtraction. -/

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


def Traceable (V' : Key e R) (S : WordSet (Tags e)) (u t : ℕ) (p : Fin V'.B.n) (y : ℕ) :=
  y ≤ t ∧ (t-y)%V'.B.n = p.val ∧ p.val ∈ V'.B.A ∧
  ((t-y:ℕ) : ZMod V'.s) ∈ frame (span V'.h u) V'.ℓ (V'.signal p.val)
    (ink S V'.h u (V'.B.col p.val))

def trace (V V' : Key e R) (A : Finset (ZMod R)) (σ : ℕ → ZMod R)
    (S : WordSet (Tags e)) (u t v : ℕ) (p : Fin V'.B.n) :=
  (V.stage A σ S v).filter (V'.Traceable S u t p)

def ledger (V V' : Key e R) (A : Finset (ZMod R)) (σ : ℕ → ZMod R)
    (S : WordSet (Tags e)) (u t : ℕ) (p : Fin V'.B.n) :=
  (V.oldRows V').biUnion fun v => V.trace V' A σ S u t v p

def widthAt (V : Key e R) (v : ℕ) := 65 * (span V.h (min v V.h) * 2^(v-V.h))

variable {p' : Fin V'.B.n}

lemma Traceable.matching (r : V'.Traceable S u t p' y) :
    y+p'.val ≡ t [MOD V'.B.n] := by
  obtain ⟨hl,he,_⟩ := r
  rw [← he]
  exact ((Nat.mod_modEq _ _).add_left y).trans (by rw [Nat.add_sub_of_le hl])

lemma Traceable.old (g : V.Path V') (r : V'.Traceable S u t p' y) :
    turn V.B.n t (p'.val%V.B.n) = y%V.B.n :=
  small_remainder (r.matching.of_dvd g.divides) V.B.pos

lemma trace_volume (s : V.Drawn S) (g : V.Path V') (hv : v ∈ V.oldRows V')
    (A : Finset (ZMod R)) (σ : ℕ → ZMod R) (u t : ℕ) :
    #(retained (V.trace V' A σ S u t) v) * 2^(min v V.h) ≤ V.price V'.B (min v V.h) := by
  apply le_trans _ (historical s g.low (slot (old_level hv)) A σ t)
  apply Nat.mul_le_mul_right
  refine card_le_card_of_injOn Fin.val ?_ (fun _ _ _ _ he => Fin.ext he)
  intro p hp
  obtain ⟨y,hy⟩ := (mem_filter.mp hp).2
  obtain ⟨hy,hr⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hr.2.2.1,y,hy,hr.matching⟩

lemma trace_old (g : V.Path V') (hy : y ∈ V.trace V' A σ S u t v p') :
    y < V.B.n * R * V.widthAt v ∧ y ≤ t ∧
      (y:ZMod R) - σ (turn V.B.n t (p'.val%V.B.n)) ∈ A := by
  obtain ⟨hy,hr⟩ := mem_filter.mp hy
  obtain ⟨_,_,_,_,r⟩ := receipt hy
  rw [hr.old g]
  refine ⟨?_,hr.1,r.aux⟩
  apply (slip_range hy).2.trans_eq
  unfold size widthAt ℓ
  ring

lemma trace_group [Fact R.Prime] (g : V.Path V')
    (A : Finset (ZMod R)) (σ : ℕ → ZMod R) (S : WordSet (Tags e))
    (u t : ℕ) (p : Fin V'.B.n) :
    Grouped A V'.B.n t p.val 65 (V.ledger V' A σ S u t p) := by
  constructor
  · refine ⟨σ (turn V.B.n t (p.val%V.B.n)),?_⟩
    intro y hy
    obtain ⟨_,_,hy⟩ := mem_biUnion.mp hy
    exact (trace_old g hy).2.2
  · intro y hy
    obtain ⟨v,hv,hy⟩ := mem_biUnion.mp hy
    have hh := trace_old g hy
    refine ⟨hh.1.trans_le ?_,hh.2.1,(mem_filter.mp hy).2.2.1⟩
    calc
      _ ≤ V.B.n * R * (65 * V.jump V') :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (old_fit g hv))
      _ = _ := by rw [← g.multiply]; ring

lemma trace_history [Fact R.Prime] (g : V.Path V')
    (A : Finset (ZMod R)) (σ : ℕ → ZMod R) (S : WordSet (Tags e))
    (u t : ℕ) :
    History A V.B.n (V.jump V') V'.s t (span V'.h u) V'.ℓ
      (V.ledger V' A σ S u t) (V.oldRows V') V.widthAt Fin.val
      (fun p => (V'.signal p.val : ZMod V'.s)) (fun p => if p.val ∈ V'.B.A then ink S V'.h u (V'.B.col p.val) else ∅)
      (V.trace V' A σ S u t) := by
  refine ⟨fun _ => Subset.rfl,fun _ _ p =>
    ⟨⟨σ (turn V.B.n t (p.val%V.B.n)),fun _ hx => trace_old g hx⟩,?_⟩⟩
  intro y hy
  have hh := (mem_filter.mp hy).2
  rw [g.multiply,ite_eq_left hh.2.2.1]
  exact ⟨hh.2.1,hh.2.2.2⟩

end Key

end Erdos749.Sound
