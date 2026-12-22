import Erdos749.SoundStem

/-! Full levels against each other. First use the compressed product
table, then the short-suffix charge. -/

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


def pad (V : Key e R) (A : Finset (ZMod R)) (σ : ℕ → ZMod R) (S : WordSet (Tags e)) (w : ℕ) :=
  (range w).biUnion fun v => V.shell A σ S V.h v

def docked (V : Key e R) (A : Finset (ZMod R)) (σ : ℕ → ZMod R)
    (S : WordSet (Tags e)) (w v t d x : ℕ) :=
  ∃ a ∈ V.low A σ, ∃ a' ∈ V.low A σ, a+a'=d ∧ V.clutch S w v t a a' x

lemma docked_cost (s : V.Drawn S) (hA : Trellis.Bound A A c)
    (hw : w < amp e) (hv : v ≤ w) (σ : ℕ → ZMod R) (t d : ℕ) :
    Costs (V.docked A σ S w v t d) (loadPrice e c * duoPrice e) :=
  meter_mul _ s hA le_rfl (Nat.two_pow_pos _) σ d t t (V.clutch S w v t)
    (fun _ ha _ _ _ => clutch_price s hw hv t ha _)

set_option maxRecDepth 8192 in
lemma docking (hw : w < amp e)
    (hx : x ∈ V.shell A σ S V.h w) (hy : y ∈ V.pad A σ S (w+1)) (ht : x+y=t) :
    ∃ v ∈ range (w+1), ∃ d ∈ choices V.ℓ 2 t, V.docked A σ S w v t d x := by
  obtain ⟨v,hv,hy⟩ := mem_biUnion.mp hy
  obtain ⟨a,b,z,k,r⟩ := receipt hx
  obtain ⟨a',b',z',k',r'⟩ := receipt hy
  have hh := two_choices r.under r'.under r.cash_mod r'.cash_mod ht
  have he := r.join r' ht
  have hm := whole_ticket (Z:=V.Z t t) r.col r'.col r.letter r'.letter he (V.Z_lt t t _ _)
  refine ⟨v,hv,_,hh,a,r.low,a',r'.low,rfl,b,hm,_,_,_,r.full,stem_lt r'.low b',?_,
    r.high_coin hw k' (mem_Icc.mp r'.lift).2 r'.hem⟩
  rw [← r'.full,ht]

def fullPrice (e c : ℕ) := amp e * (2*(loadPrice e c * duoPrice e))

theorem full_bill (s : V.Drawn S) (hA : Trellis.Bound A A c)
    (hw : w < amp e) (σ : ℕ → ZMod R) (t : ℕ) :
    Costs (PairAt (V.shell A σ S V.h w) (V.pad A σ S (w+1)) t) (fullPrice e c) := by
  refine Costs.weaken (Costs.uniform (range (w+1))
    (fun v x => ∃ d ∈ choices V.ℓ 2 t, V.docked A σ S w v t d x)
      ?_ ?_) (Nat.mul_le_mul_right (2*(loadPrice e c*duoPrice e)) ((card_range _).le.trans hw))
  · rintro x ⟨hx,y,hy,ht⟩
    exact docking hw hx hy ht
  · intro v hv
    exact Costs.weaken (Costs.uniform _ (V.docked A σ S w v t) (fun _ hx => hx)
      (fun _ _ => docked_cost s hA hw (Nat.lt_succ_iff.mp (mem_range.mp hv)) σ t _))
      (Nat.mul_le_mul_right _ (choices_le V.positive ..))

end Key

end Erdos749.Sound
