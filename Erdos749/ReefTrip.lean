import Erdos749.ReefQuay

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

variable {X Y Z U V T : Finset ℕ}
structure Trip (R : ℕ) (X Y Z : Finset ℕ) (B : ℕ) : Prop where
  start : Sound R X B
  half : Sound R Y B
  stop : Sound R Z B
  halfway : Sits R Y
  final : Sits R Z
  first : Calm R X Y B
  second : Calm R Y Z B

lemma Trip.stack (h : Trip R X Y Z B) (g : Trip M U V T K) :
    Trip (R*M) (Reef.stack R X U) (Reef.stack R Y V) (Reef.stack R Z T) (B*K) :=
  ⟨h.start.stack g.start,h.half.stack g.half,h.stop.stack g.stop,
    stack_sits h.halfway g.halfway,stack_sits h.final g.final,
    Calm.stack h.start.positive h.first g.first,Calm.stack h.start.positive h.second g.second⟩

lemma Trip.clip (h : Trip R X Y Z B) : Trip R (clipTo R X) Y Z B :=
  ⟨h.start.clip,h.half,h.stop,h.halfway,h.final,h.first.clip,h.second⟩

lemma Trip.weaken (h : Trip R X Y Z B) (hb : B ≤ K) : Trip R X Y Z K :=
  ⟨h.start.weaken hb,h.half.weaken hb,h.stop.weaken hb,
    h.halfway,h.final,h.first.weaken hb,h.second.weaken hb⟩

lemma Trip.stop_short (h : Sound R X B) :
    Trip R X (clipTo R X) (clipTo R X) B :=
  ⟨h,h.clip,h.clip,clip_sits h.positive _,clip_sits h.positive _,h.calm.clip.swap,h.clip.calm⟩

lemma trip_zero : Trip 1 {0} {0} {0} 1 :=
  ⟨sound_zero,sound_zero,sound_zero,by simp [Sits],by simp [Sits],
    sound_zero.calm,sound_zero.calm⟩

lemma Trip.change_goal (h : Trip R X Y Z B) (hg : Sound R T B)
    (ht : Sits R T) (hc : Calm R Y T B) : Trip R X Y T B :=
  ⟨h.start,h.half,hg,h.halfway,ht,h.first,hc⟩

variable (ρ : Fin n → ℕ) (U : Bool → Fin n → Finset ℕ)
  (I : Finset (Fin n)) (e : Fin n → ℕ)

def pairUp := bump I (bump I e)
def after (b : Bool) := if b then e else bump I e
def beam (b : Bool) := leg ρ U I (after I e b) b
def raw := stack (circumference ρ I) (beam ρ U I e false) (beam ρ U I e true)
def clean := stack (circumference ρ I) (clipTo (circumference ρ I) (beam ρ U I e false))
    (clipTo (circumference ρ I) (beam ρ U I e true))
def size := circumference ρ I * circumference ρ I

lemma after_le (he : ∀ i, pairUp I e i ≤ K) (b : Bool) :
    ∀ i, bump I (after I e b) i ≤ K := by
  intro i
  specialize he i
  by_cases hi : i ∈ I <;> cases b <;> simp [after,pairUp,bump,hi] at * <;> omega

lemma flat_peel (h : ∀ i, e i % 2 = 0) : yard ρ U (pairUp I e) =
    stack (size ρ I) (raw ρ U I e) (yard ρ U e) := by
  have hh (i : Fin n) (hi : i ∈ I) : face (bump I e i) = false := by
    specialize h i
    simp [face,bump,hi]; omega
  have ht (i : Fin n) (_ : i ∈ I) : face (e i) = true := by simp [face,h]
  rw [pairUp,peel ρ U I _ false hh,peel ρ U I _ true ht,size,raw,stack_assoc]
  rfl

end Erdos749.Reef
