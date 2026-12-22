import Erdos749.SoundCarry

/-! A single interior peak bound against *all* smaller partial levels.
For each low pair the larger rotation is held fixed across that union. -/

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


def partials (V : Key e R) (A : Finset (ZMod R)) (σ : ℕ → ZMod R)
    (S : WordSet (Tags e)) (u : ℕ) :=
  (range (min V.h (u+1))).biUnion fun v => V.shell A σ S v 0

def booth (V : Key e R) (S : WordSet (Tags e)) (u t d r a a' : ℕ) :=
  ticket S (names e) V.h u r (V.Z t d) (V.indexOf a) (V.indexOf a')
    (turn (span V.h u) (V.zed a) (r % span V.h u))

def portion (V : Key e R) (S : WordSet (Tags e)) (u t d r a a' x : ℕ) :=
  ∃ b ∈ V.booth S u t d r a a',
    V.cash u a b (((t-d)/V.ℓ-r)/span V.h u) = x

def desk (V : Key e R) (A : Finset (ZMod R)) (σ : ℕ → ZMod R)
    (S : WordSet (Tags e)) (u t d r x : ℕ) :=
  ∃ a ∈ V.low A σ, ∃ a' ∈ V.low A σ, a+a'=d ∧ V.portion S u t d r a a' x

lemma desk_price (s : V.Drawn S) (hA : Trellis.Bound A A c) (hu : u ≤ V.h)
    (σ : ℕ → ZMod R) (t d r : ℕ) (hr : r ∈ choices (span V.h u) 66 ((t-d)/V.ℓ)) :
    Costs (V.desk A σ S u t d r) (loadPrice e c) := by
  have hh : r < 2^(u+8) := by
    have := (mem_choices.mp hr).1
    rw [pow_add]
    have := span_le V.h u
    omega
  apply meter s hA hu hh σ d t d (V.portion S u t d r)
  intro a _ a' _ _
  refine Costs.weaken (Costs.project (V.booth S u t d r a a')
    (fun b => V.cash u a b (((t-d)/V.ℓ-r)/span V.h u)) (fun _ hx => hx)) ?_
  exact ticket_le ((turn_lt (span_pos V.W.pos _) _ _).trans_le (span_le ..))

set_option maxRecDepth 8192 in
lemma find_desk (hu : u ≤ V.h)
    (hx : x ∈ V.shell A σ S u w) (hy : y ∈ V.partials A σ S u) (ht : x+y=t) :
    ∃ d ∈ choices V.ℓ 2 t, ∃ r ∈ choices (span V.h u) 66 ((t-d)/V.ℓ),
      V.desk A σ S u t d r x := by
  obtain ⟨v,hv,hy⟩ := mem_biUnion.mp hy
  obtain ⟨hv',hv⟩ := lt_min_iff.mp (mem_range.mp hv)
  have hv := Nat.lt_succ_iff.mp hv
  obtain ⟨a,b,z,k,r⟩ := receipt hx
  obtain ⟨a',b',z',k',r'⟩ := receipt hy
  have hw := two_choices r.under r'.under r.cash_mod r'.cash_mod ht
  have hl := r'.eq
  rw [r'.partial rfl,cash,span_partial hv'] at hl
  have he := ht
  rw [r.eq,hl,cash] at he
  have hh := (take_low V.positive he).symm
  have hh' := (digit_lt (z:=V.zed a') (b:=b') (Nat.two_pow_pos v) (mem_Icc.mp r'.lift).2)
    |>.trans_le (Nat.mul_le_mul_left 65 (partial_size hv hv' hu))
  obtain ⟨hr,hr'⟩ := residual (span_pos V.W.pos _) (turn_lt (span_pos V.W.pos _) _ _) hh' hh
  refine ⟨_,hw,_,hr,a,r.low,a',r'.low,rfl,b,?_,?_⟩
  · have hq := zed_pair r.low r'.low ((mem_choices.mp hw).2.of_mul_right _)
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp r'.lift
    exact partial_ticket (Z:=V.Z t (a+a')) r.col r'.col hu hv hv' r.letter r'.letter
      (V.zed_lt _) (V.zed_lt _) hq (V.Z_lt t (a+a') _ _) h₁ h₂ rfl
  · rw [hr']
    exact r.eq.symm

def insidePrice (e c : ℕ) := 2 * (66 * loadPrice e c)

theorem partial_bill (s : V.Drawn S) (hA : Trellis.Bound A A c)
    (hu : u ≤ V.h) (σ : ℕ → ZMod R) (w t : ℕ) :
    Costs (PairAt (V.shell A σ S u w) (V.partials A σ S u) t) (insidePrice e c) := by
  refine Costs.weaken (Costs.uniform (choices V.ℓ 2 t)
    (fun d x => ∃ r ∈ choices (span V.h u) 66 ((t-d)/V.ℓ), V.desk A σ S u t d r x)
    ?_ ?_) (Nat.mul_le_mul_right (66 * loadPrice e c) (choices_le V.positive ..))
  · rintro x ⟨hx,y,hy,ht⟩
    exact find_desk hu hx hy ht
  · intro d _
    exact Costs.weaken (Costs.uniform _ (V.desk A σ S u t d) (fun _ hx => hx)
      (desk_price s hA hu σ t d)) (Nat.mul_le_mul_right _ (choices_le (span_pos V.W.pos _) ..))

end Key

end Erdos749.Sound
