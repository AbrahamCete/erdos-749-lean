import Erdos749.ReefTrip

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

variable {g : Pattern d n} {U : Bool → Fin n → Finset ℕ}
    {X : Bool → Finset F} {τ : Bool → Fin n → F} {I : Finset (Fin n)}
    {e : Fin n → ℕ} {ρ : Fin n → ℕ}

def atlas (g : Pattern d n) (K : ℕ) :=
  univ.image fun z : Finset (Fin n) × (Fin n → Fin (K+1)) =>
    fun b => vent g z.1 (after z.1 (fun i => (z.2 i).val) b)

lemma listed (g : Pattern d n) (he : ∀ i, e i ≤ K) (I : Finset (Fin n)) :
    (fun b => vent g I (after I e b)) ∈ atlas g K :=
  mem_image.mpr ⟨(I,fun i => ⟨e i,Nat.lt_succ_of_le (he i)⟩),mem_univ _,rfl⟩

lemma pair_later (he : ∀ i, pairUp I e i ≤ K) : ∀ i, e i ≤ K := by
  intro i
  specialize he i
  by_cases hi : i ∈ I <;> simp [pairUp,bump,hi] at he <;> omega

/-- The receiving patch for an ordinary mask is independent of the
other panels and their order. -/
def Receiving (a : ℕ) (ρ : Fin n → ℕ) (I : Finset (Fin n)) (P : Finset ℕ) :=
  Ordinary a (circumference ρ I) →
    Sits (size ρ I) P ∧ Complete (size ρ I) P ∧ Sound (size ρ I) P 16384

structure Atlas (a : ℕ) (ρ : Fin n → ℕ) (K H : ℕ)
    (U : Bool → Fin n → Finset ℕ) (P : Finset (Fin n) → Finset ℕ) : Prop where
  positive : 0 < H
  rad : ∀ i, 0 < ρ i
  panels : ∀ I, Receiving a ρ I (P I)
  walk : ∀ I e, (∀ i, pairUp I e i ≤ K) →
    Trip (size ρ I) (raw ρ U I e) (clean ρ U I e)
      (if Ordinary a (circumference ρ I) then P I else clean ρ U I e) H

lemma anchors [NeZero R] (hg : Fine g k) (hm : 0 < m)
    (hR : R = 3^(m*d)-1) (c : Cyclic (m*d) R)
    (hX : Gallery m B (atlas g K) X) (ht : Tags m g τ) (h : Allowed g c X τ U)
    (I : Finset (Fin n)) :
    ∃ P, Receiving (m*d) (g.radix m) I P ∧
      (Ordinary (m*d) (circumference (g.radix m) I) →
        ∀ e, (∀ i, e i ≤ K) → Calm (size (g.radix m) I)
          (clean (g.radix m) U I e) P (128*B)) := by
  by_cases ho : Ordinary (m*d) (circumference (g.radix m) I)
  · obtain ⟨P,hp,hc,hs,hh⟩ := visiting hg hm hR c hX ht h I rfl ho
    exact ⟨P,fun _ => ⟨hp,hc,hs⟩,fun _ e he => hh _ (listed g he I)⟩
  · exact ⟨∅,fun h => (ho h).elim,fun h => (ho h).elim⟩

def toll (n B D : ℕ) := ((2*D*B)^2+B)^n

lemma access (hg : Fine g k) (hm : 0 < m) (hb : 0 < B)
    (hw : Narrow (g.radix m) U (d^K))
    (hr : ∀ b i, Rich (g.radix m i) (U b i) ((2*d^K*B)^2))
    (hc : ∀ b i, Calm (g.radix m i) (U b i) (U b i) B)
    (I : Finset (Fin n)) (e : Fin n → ℕ) (he : ∀ i, pairUp I e i ≤ K) (b : Bool) :
    Sound (circumference (g.radix m) I) (beam (g.radix m) U I e b) (toll n B (d^K)) := by
  have hd := pow_pos g.pos K
  have hh := pin hg hm (after_le I e he b)
  refine ⟨circumference_pos _ _ (fun i => Nat.zero_lt_of_lt (rad_gt hg hm i)),
    hh.separate hw hd b,?_,?_⟩
  · exact (hh.rich hw hd hr (by positivity) b).weaken
      (Nat.pow_le_pow_left (Nat.le_add_right ..) _)
  · exact (hh.calm hw hd hc hb b).weaken
      (Nat.pow_le_pow_left (Nat.le_add_left ..) _)

end Erdos749.Reef
