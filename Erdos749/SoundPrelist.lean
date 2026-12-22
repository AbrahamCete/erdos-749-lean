import Erdos749.SoundTransit

/-! Prelists are sets of possible later low integers. A single such
integer fixes the low residue on the old side. -/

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


def prelist (V : Key e R) (C : Base e) (A : Finset (ZMod R)) (σ : ℕ → ZMod R)
    (S : WordSet (Tags e)) (u w t : ℕ) :=
  C.A.filter fun p => ∃ x ∈ V.shell A σ S u w, x+p ≡ t [MOD C.n]

lemma residue_eq (g : Below V.B C) (hx : x%V.B.n ∈ V.B.A)
    (hp : p ∈ C.A) (ht : x+p ≡ t [MOD C.n]) :
    V.B.pat (x%V.B.n) * C.pat p %ₘ V.B.f =
      remainder V.B C t (V.B.col (x%V.B.n)) (C.col p) :=
  g.product hx hp (((Nat.mod_modEq x _).add_right p).trans (ht.of_dvd g.dvd))

def depthGap (V : Key e R) (C : Base e) := V.B.depth+C.depth-V.B.height

def price (V : Key e R) (C : Base e) (u : ℕ) := #(names e)*#(names e) *
  (2^(budget e) * overhang e V.h (V.depthGap C) u)

theorem historical (s : V.Drawn S) (g : Below V.C C) (h : V.Slot u w)
    (A : Finset (ZMod R)) (σ : ℕ → ZMod R) (t : ℕ) :
    #(V.prelist C A σ S u w t) * 2^u ≤ V.price C u := by
  have gh := V.step.high.trans g
  refine silt_labelled s.blind V.W.pos h.high V.W.card V.step.apart V.B.st.monic
    V.B.packet C.packet (remainder V.B C t) (fun _ j => V.ratioAt C t j) _
      (fun _ j => C.serial j) ?_
  intro p hp
  obtain ⟨hp,x,hx,ht⟩ := mem_filter.mp hp
  obtain ⟨a,b,z,k,r⟩ := receipt hx
  refine ⟨_,V.B.name r.word,_,C.name hp,_,V.B.kept r.word,_,C.kept hp,
    residue_eq (V.step.low.trans g) r.word hp ht,alive gh hp t,?_,C.serial_pat hp⟩
  rw [cross gh hp (ht.of_dvd gh.dvd)]
  exact r.shadow h

def arrivals (V : Key e R) (S : WordSet (Tags e)) (t : ℕ) (i j : Tags e) :=
  contacts V.W.H V.B.f V.B.stock V.C.stock (keys V.d S i)
    (remainder V.B V.C t i j) (V.ratioAt V.C t j)

def front (V : Key e R) (S : WordSet (Tags e)) (t : ℕ) :=
  (names e).biUnion fun i => (names e).biUnion fun j =>
    (V.arrivals S t i j).image fun p => V.C.serial j p.1.2

theorem front_limit (s : V.Drawn S) (t : ℕ) :
    #(V.front S t) ≤ 2^(budget e) * roundPrice e := by
  refine le_trans ?_ (adjacent V.canvas V.B.st.monic V.step.apart V.step.width V.B.packet
    V.C.packet V.B.θ V.C.θ V.step.gap s.mix (V.B.target t)
    (inv_ne_zero (Glass.nz V.W.d t)))
  apply card_biUnion_le.trans
  refine sum_le_sum fun i _ => card_biUnion_le.trans (sum_le_sum fun j _ => card_image_le)

lemma on_front (hx : x ∈ V.shell A σ S V.h w) (hp : p ∈ V.C.A)
    (ht : x+p ≡ t [MOD V.C.n]) : p ∈ V.front S t := by
  obtain ⟨a,b,z,k,r⟩ := receipt hx
  have hr := residue_eq V.step.low r.word hp ht
  rw [r.low_mod] at hr
  refine mem_biUnion.mpr ⟨_,r.col,mem_biUnion.mpr ⟨_,V.C.name hp,
    mem_image.mpr ⟨((V.ptr a,V.C.pat p),V.d.read b),?_,V.C.serial_pat hp⟩⟩⟩
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨ptr_ok r.low,V.C.kept hp⟩,
    mem_image_of_mem _ r.letter⟩,hr,?_⟩
  exact (cross V.step.high hp (ht.of_dvd V.step.high.dvd) (V.ptr a)).trans r.balance

end Key

end Erdos749.Sound
