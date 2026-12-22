import Erdos749.SoundClock
import Erdos749.Setup

/-! The global ordinary peak of a finite arc, not a local cyclic
or one-step peak. Every earlier level participates. -/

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

namespace Production
variable {P : Production e R c}

open AdditiveCombinatorics

def bill (P : Production e R c) (t d x : ℕ) :=
  ∃ i < P.N, ∃ v ∈ (P.row i).levels, P.stamp i v = d ∧ PairAt (P.scene i v) (P.Past i v) t x

def upperWord (P : Production e R c) (t x : ℕ) := ∃ d ∈ zone R t, P.bill t d x

lemma single_bill (h : mature e c) (P : Production e R c) (t d : ℕ) :
    Costs (P.bill t d) (sceneCap e) := by
  intro T hT
  rcases T.eq_empty_or_nonempty with ht|ht
  · simp [ht]
  obtain ⟨x,hx⟩ := ht
  obtain ⟨i,hi,v,hv,he,_⟩ := hT x hx
  refine with_past h hi hv t T ?_
  intro y hy
  obtain ⟨j,hj,w,hw,hf,hy⟩ := hT y hy
  obtain ⟨rfl,rfl⟩ := identity hi hv hj hw (he.trans hf.symm)
  exact hy

lemma upper_cost (h : mature e c) (P : Production e R c) (t : ℕ) :
    Costs (P.upperWord t) (9*sceneCap e) :=
  (Costs.uniform _ (P.bill t) (fun _ hx => hx) (fun _ _ => single_bill h P _ _)).weaken
    (Nat.mul_le_mul_right _ (zone_size ..))

lemma face (hi : i < P.N) (hv : v ∈ (P.row i).levels)
    (hj : j < P.N) (hw : w ∈ (P.row j).levels) (he : P.stamp j w ≤ P.stamp i v)
    (hx : x ∈ P.scene i v) (hy : y ∈ P.scene j w) (ht : x+y=t) : P.upperWord t x := by
  have hh : PairAt (P.scene i v) (P.Past i v) t x :=
    ⟨hx,y,before hi hv hj hw he hy,ht⟩
  exact ⟨_,in_zone hi hv hh,i,hi,v,hv,rfl,hh⟩

lemma orientation (hx : x ∈ P.cast) (hy : y ∈ P.cast) (ht : x+y=t) :
    P.upperWord t x ∨ P.upperWord t y := by
  obtain ⟨i,hi,v,hv,hx⟩ := P.cast_mem.mp hx
  obtain ⟨j,hj,w,hw,hy⟩ := P.cast_mem.mp hy
  rcases le_total (P.stamp j w) (P.stamp i v) with hh|hh
  · exact Or.inl (face hi hv hj hw hh hx hy ht)
  · exact Or.inr (face hj hw hi hv hh hy hx ((add_comm ..).trans ht))

lemma peak_cost (h : mature e c) (P : Production e R c) (t : ℕ) :
    Costs (PairAt P.cast P.cast t) (arcCap e) := by
  have hz := P.G.start
  have hu : 9*sceneCap e + 9*sceneCap e ≤ arcCap e :=
    Power.add (s:=1001*e+e/4+12)
      (Power.mul (show 9 ≤ 2^4 by decide) le_rfl (by omega))
      (Power.mul (show 9 ≤ 2^4 by decide) le_rfl (by omega)) (by omega)
  have hc := upper_cost h P t
  have hh : Costs (fun x => x ≤ t ∧ P.upperWord t (t-x)) (9*sceneCap e) :=
    hc.pull (fun x => t-x) (fun _ hx => hx.2) (fun x y hx hy he => by omega)
  apply ((hc.add hh).weaken hu).restrict
  rintro x ⟨hx,y,hy,ht⟩
  rcases orientation hx hy ht with h|h
  · exact Or.inl h
  · exact Or.inr ⟨by omega,by rwa [show t-x=y by omega]⟩

lemma to_sum {U : Set ℕ}
    (h : Costs (fun x => x ∈ U ∧ ∃ y ∈ U, x+y=t) n) :
    sumRep U t ≤ n := by
  rw [sumRep_def]
  let T := (antidiagonal t).filter fun z => z.1 ∈ U ∧ z.2 ∈ U
  have hi : Set.InjOn Prod.fst (↑T : Set (ℕ × ℕ)) := by
    rintro ⟨x,y⟩ hx ⟨z,w⟩ hz he
    have hu : x+y=t := mem_antidiagonal.mp (mem_filter.mp hx).1
    have hv : z+w=t := mem_antidiagonal.mp (mem_filter.mp hz).1
    change x=z at he
    exact Prod.ext he (show y=w by omega)
  change #T ≤ _
  rw [← card_image_of_injOn hi]
  apply h
  intro x hx
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hx
  obtain ⟨hab,ha,hb⟩ := mem_filter.mp hab
  exact ⟨ha,b,hb,mem_antidiagonal.mp hab⟩

theorem peak (h : mature e c) (P : Production e R c) (t : ℕ) :
    sumRep (↑P.cast) t ≤ arcCap e := to_sum (peak_cost h P t)

end Production

end Erdos749.Sound
