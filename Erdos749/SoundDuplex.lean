import Erdos749.SoundPartials

/-! A common charge for suffix against suffix, and main word against
the preceding suffix. Here the larger lift can be arbitrarily large. -/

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


def duplex (V : Key e R) (S : WordSet (Tags e)) (u v : ℕ) (i : Tags e) (z t x : ℕ) :=
  ∃ b ∈ ink S V.h u i, ∃ k, x=turn (span V.h u) z b + k * span V.h u ∧
    ∃ c ∈ hem S v, ∃ l ≤ 64, x+(c+l*2^v)=t

def repack (V : Key e R) (S : WordSet (Tags e)) (u v : ℕ) (i : Tags e) (z t r l x : ℕ) :=
  ∃ b ∈ retracted S V.h u v i (marker e) z 0 (r-l*2^v),
    turn (span V.h u) z b + (t-r)/span V.h u * span V.h u = x

lemma packed (hu : u ≤ V.h) (hv : v ≤ u) (hv' : v < V.h)
    {i : Tags e} (hx : V.duplex S u v i z t x) :
    ∃ r ∈ choices (span V.h u) 66 t, ∃ l ∈ range 65, V.repack S u v i z t r l x := by
  obtain ⟨b,hb,k,rfl,c,hc,l,hl,he⟩ := hx
  have hh : c+l*2^v < 65*span V.h u := by
    have := Nat.mul_le_mul_right (2^v) hl
    have := hem_small hc
    have := partial_size hv hv' hu
    omega
  obtain ⟨hr,hr'⟩ := residual (span_pos V.W.pos _) (turn_lt (span_pos V.W.pos _) z b) hh he
  obtain ⟨b',hb',rfl⟩ := hem_mem hc hv'
  exact ⟨_,hr,l,mem_range.mpr (by omega),b,
    mem_filter.mpr ⟨hb,b',hb',by rw [← add_assoc,Nat.add_sub_cancel]⟩,by rw [hr']⟩

def duoPrice (e : ℕ) := 66 * (65 * hemPrice e)

lemma duplex_price (s : V.Drawn S) {i : Tags e} (hi : i ∈ names e)
    (hu : u ≤ V.h) (hv : v ≤ u) (hw : v < amp e) (hz : z < V.s) (t : ℕ) :
    Costs (V.duplex S u v i z t) (duoPrice e) := by
  have hv' := hw.trans V.delay
  refine Costs.weaken (Costs.uniform (choices (span V.h u) 66 t)
    (fun r x => ∃ l ∈ range 65, V.repack S u v i z t r l x)
    (fun _ hx => packed hu hv hv' hx) ?_) (Nat.mul_le_mul_right (65*hemPrice e)
      (choices_le (span_pos V.W.pos _) ..))
  intro r _
  refine Costs.weaken (Costs.uniform (range 65) (V.repack S u v i z t r)
    (fun _ hx => hx) ?_) (Nat.mul_le_mul_right (hemPrice e) (card_range _).le)
  intro l _
  refine Costs.weaken (Costs.project _ (fun b => turn (span V.h u) z b +
    (t-r)/span V.h u * span V.h u) (fun _ hx => hx)) ?_
  exact s.tail.retract hi (marker_mem (by have := V.start; omega)) hu hv hv' hw hz
    V.W.positive _

def lifted (V : Key e R) (S : WordSet (Tags e)) (u v : ℕ) (i : Tags e)
    (z m a t x : ℕ) :=
  ∃ X Y d, x=a+m*X ∧ d<m ∧ x+(d+m*Y)=t ∧ V.duplex S u v i z (X+Y) X

lemma lifted_price (s : V.Drawn S) {i : Tags e} (hi : i ∈ names e)
    (hu : u ≤ V.h) (hv : v ≤ u) (hw : v < amp e) (hz : z < V.s)
    (ha : a < m) (t : ℕ) :
    Costs (V.lifted S u v i z m a t) (duoPrice e) := by
  let T := (t-(a+turn m t a))/m
  apply Costs.pull (duplex_price s hi hu hv hw hz T) (fun x => x/m)
  · rintro x ⟨X,Y,d,rfl,hd,he,hx⟩
    rw [show T=X+Y by unfold T; rw [← fill ha hd he]; exact take_low (by omega) he,
      Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt ha,zero_add]
    exact hx
  · rintro x y ⟨X,_,_,rfl,_⟩ ⟨Y,_,_,rfl,_⟩ he
    have hm : 0 < m := by omega
    rw [Nat.add_mul_div_left _ _ hm,Nat.add_mul_div_left _ _ hm] at he
    rw [add_left_cancel he]

end Key

end Erdos749.Sound
