import Erdos749.SoundDuplex

/-! The residue of a fully lifted old letter leaves only a suffix.
This statement also applies when that residue is exactly the low
coordinate of the following block. -/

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


abbrev trunk (V : Key e R) := V.ℓ*V.s

lemma trunk_pos (V : Key e R) : 0 < V.trunk := Nat.mul_pos V.positive V.W.positive

def stem (V : Key e R) (a b : ℕ) := a + V.ℓ * turn V.s (V.zed a) b

lemma stem_lt (ha : a ∈ V.low A σ) (b : ℕ) : V.stem a b < V.trunk :=
  below_product (mem_range.mp (V.low_inside _ _ ha)) (turn_lt V.W.positive ..)

lemma Slip.full (r : V.Slip A σ S V.h w x a b z k) :
    x = V.stem a b + V.trunk * (z+k*2^w) := by
  rw [r.eq,cash,show span V.h V.h=V.s from span_full _,stem,trunk]; ring

lemma Slip.stem_mod (r : V.Slip A σ S V.h w x a b z k) : x%V.trunk=V.stem a b := by
  rw [r.full,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (stem_lt r.low b)]

lemma Slip.low_rest (r : V.Slip A σ S u w x a b z k) : x%V.ℓ=a := by
  rw [r.cash_mod, Nat.mod_eq_of_lt r.under]

lemma Slip.high_coin (r : V.Slip A σ S V.h w x a b z k)
    (hw : w < amp e) (l : ℕ) (hl : l ≤ 64) {z' : ℕ} (hz' : z' ∈ Sound.hem S v) :
    V.duplex S w v (marker e) 0 (z+k*2^w+(z'+l*2^v)) (z+k*2^w) := by
  have hh := hw.trans V.delay
  obtain ⟨b,hb,rfl⟩ := hem_mem r.hem hh
  exact ⟨b,hb,k,by rw [span_partial hh],z',hz',l,hl,rfl⟩

lemma Slip.low_coin (r : V.Slip A σ S u w x a b z k) (l : ℕ) (hl : l ≤ 64)
    {z' : ℕ} (hz' : z' ∈ Sound.hem S v) :
    let X := turn (span V.h u) (V.zed a) b + (z+k*2^w)*span V.h u
    V.duplex S u v (V.indexOf a) (V.zed a) (X+(z'+l*2^v)) X :=
  ⟨b,r.letter,_,rfl,z',hz',l,hl,rfl⟩

def clutch (V : Key e R) (S : WordSet (Tags e)) (w v t a a' x : ℕ) :=
  ∃ b ∈ ticket S (names e) V.h V.h 0 (V.Z t t) (V.indexOf a) (V.indexOf a') 0,
    V.lifted S w v (marker e) 0 V.trunk (V.stem a b) t x

lemma clutch_price (s : V.Drawn S) (hw : w < amp e) (hv : v ≤ w) (t : ℕ)
    (ha : a ∈ V.low A σ) (a' : ℕ) :
    Costs (V.clutch S w v t a a') (maximum S (names e) V.h V.h 0 (V.Z t t)
      (V.indexOf a) (V.indexOf a') * duoPrice e) := by
  refine Costs.weaken (Costs.uniform _ (fun b => V.lifted S w v (marker e) 0
    V.trunk (V.stem a b) t) (fun _ hx => hx) ?_)
    (Nat.mul_le_mul_right _ (ticket_le (Nat.two_pow_pos V.h)))
  intro b _
  exact lifted_price s (marker_mem (lt_of_lt_of_le (by decide) V.start)) (hw.trans V.delay).le
    hv (hv.trans_lt hw) V.W.positive (stem_lt ha b) t

end Key

end Erdos749.Sound
