import Erdos749.SoundJourney

/-! All information at one block boundary, including the stationary
auxiliary period. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Polynomial
variable {e p q t u v w a b : ℕ}
variable {B C D : Base e}
variable {W : High} {R i j l : ℕ} {S : WordSet (Tags e)}


structure Key (e R : ℕ) where
  B : Base e
  C : Base e
  W : High
  start : 2048 ≤ e
  step : Step B C W
  pos : 0 < R
  cop : R.Coprime C.n
  near : Near B.n B.A B.A (lowError e)

namespace Key
variable (V : Key e R)

abbrev ℓ := V.B.n * R
abbrev h := V.W.h
abbrev s := V.W.s

lemma positive : 0 < V.ℓ := Nat.mul_pos V.B.pos V.pos
lemma multiplier : V.ℓ * V.s = V.C.n * R := by
  rw [V.step.next,ℓ,s,mul_right_comm]

lemma regular : R.Coprime V.B.n := V.cop.of_dvd_right V.step.low.dvd
lemma next : R.Coprime V.s := V.cop.of_dvd_right V.step.high.dvd
lemma clean : V.ℓ.Coprime V.s := V.step.cop.mul_left V.next

lemma delay : amp e < V.h :=
  (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ))
    (show e < 505*e by have := V.start; omega)).trans_le V.step.min

def d : Dial V.W.K V.s := wind V.W.d V.clean
def Z (t w : ℕ) : Chart (Tags e) :=
  tableau V.d (scores V.W.H V.B.f (V.B.depth + V.B.depth)
    (readings V.W.H V.B.f (V.B.target t) V.B.θ V.B.θ,(V.W.d.read w)⁻¹))

def charts := tables V.W.H V.d V.B.f (V.B.depth+V.B.depth) e
def strips := glints (names e) V.W.H V.d ∪
  measures V.W.H V.d V.B.f (V.B.depth+V.C.depth) e (V.W.ξ V.C)

lemma canvas : Canvas (names e) e V.h :=
  ⟨le_trans (by decide) V.start,Power.many e,V.step.max⟩

lemma charts_size : #V.charts ≤ 2^(subquota e) := tables_size V.canvas V.W.card
lemma strips_size : #V.strips ≤ 2^(subquota e) := strip_size V.canvas V.W.card

structure Drawn (S : WordSet (Tags e)) : Prop where
  small : Sparse S (names e) e V.h
  cover : Complete S (names e) e V.h
  tail : Separate (names e) V.h (tailPrice e) (tailArm e) S
  blind : Blind S (names e) e V.W.H V.d
  mix : ∀ X ∈ measures V.W.H V.d V.B.f (V.B.depth+V.C.depth) e (V.W.ξ V.C), Mark S e X
  collect : ∀ {u t : ℕ}, u ≤ V.h → t < 2^(u+8) → ∀ a b,
    ∑ i ∈ names e, ∑ j ∈ names e, maximum S (names e) V.h u t (V.Z a b) i j ≤ linePrice e

lemma obtained {F : Finset (Chart (Tags e))} {U : Finset (Strip (Tags e))}
    (c : Chosen S (names e) e V.h F U) (hf : V.charts ⊆ F) (hu : V.strips ⊆ U) :
    V.Drawn S where
  small := c.small
  cover := c.cover
  tail := c.tail
  blind _ hx := c.fits _ (hu (mem_union_left _ hx))
  mix _ hx := c.fits _ (hu (mem_union_right _ hx))
  collect h₁ h₂ a b := c.collect V.canvas h₁ h₂ fun _ hk => hf (tables_mem V.d V.W.H V.B.f
    (V.B.depth + V.B.depth) e (readings V.W.H V.B.f (V.B.target a) V.B.θ V.B.θ,(V.W.d.read b)⁻¹) hk)

end Key

structure Guard (G : Arc e) (R : ℕ) : Prop where
  pos : 0 < R
  cop : R.Coprime (G.B G.N).n

variable {G : Arc e}

def Guard.key (g : Guard G R) (hi : i < G.N) : Key e R :=
  ⟨G.B i,G.B (i+1),G.W i,G.start,G.step i hi,g.pos,
    g.cop.of_dvd_right (G.below hi le_rfl).dvd,(G.active i hi.le).choose_spec.cover⟩

lemma shelf_size (e : ℕ) : 497*e+1 + subquota e ≤ quota e := by
  have hh : 2*subquota e ≤ quota e := Power.mul (le_refl (2^1)) le_rfl (by omega)
  have := Nat.lt_two_pow_self (n:=509*e+12)
  unfold subquota at *
  omega

lemma many_names (e : ℕ) : Fintype.card (Tags e) ≤ 2^(122*e) := by
  rw [Fintype.card_finset,Fintype.card_fin,show Power.width e = 122*e by
    unfold Power.width Power.labels; omega]

theorem Guard.sample (g : Guard G R) :
    ∃ S : WordSet (Tags e), ∀ i, ∀ hi : i < G.N, (g.key hi).Drawn S := by
  let V (i : Fin G.N) := g.key i.isLt
  let F := univ.biUnion (fun i => (V i).charts)
  let U := univ.biUnion (fun i => (V i).strips)
  have hN : #(univ : Finset (Fin G.N)) ≤ 2^(497*e+1) := by
    rw [card_univ,Fintype.card_fin]; exact G.steps
  have hc : Canvas (names e) e (2^(507*e)) :=
    ⟨le_trans (by decide) G.start,Power.many _,le_rfl⟩
  have hf : #F ≤ 2^(quota e) :=
    (card_biUnion_le_card_mul _ _ _ fun i _ => (V i).charts_size).trans
      (Power.mul hN le_rfl (shelf_size e))
  have hu : #U ≤ 2^(quota e) :=
    (card_biUnion_le_card_mul _ _ _ fun i _ => (V i).strips_size).trans
      (Power.mul hN le_rfl (shelf_size e))
  obtain ⟨S,_,hs⟩ := hc.choose (many_names e) hf hu (by
    intro X hx
    obtain ⟨i,_,hx⟩ := mem_biUnion.mp hx
    exact strip_exact (V i).step.max hx)
  have hw (i : Fin G.N) : (V i).Drawn S := by
    refine (V i).obtained (hs _ (V i).W.pos (V i).step.max) ?_ ?_
    · exact fun _ hx => mem_biUnion.mpr ⟨i,mem_univ _,hx⟩
    · exact fun _ hx => mem_biUnion.mpr ⟨i,mem_univ _,hx⟩
  exact ⟨S,fun i hi => hw ⟨i,hi⟩⟩

end Erdos749.Sound
