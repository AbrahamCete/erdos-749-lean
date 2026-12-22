import Erdos749.SoundActive

/-! A reset keeps both the old station and the new high place
available for testing every subsequent row. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Polynomial
variable {e h p q t u v w a b : ℕ}
variable {B C D : Base e}
open Power
variable {W : High} {T : Finset ℕ}


variable {K : Type} [Field K] [Fintype K]

def splice (B : Base e) (g : Word) (H : Place K h) (d : Dial K (period h))
    (D : Station H.read g) (hc : B.n.Coprime (period h)) (hf : IsCoprime B.f g)
    (a : Fin (width e) → B.R × K) : Base e :=
  ⟨B.R × K,B.f*g,B.n*period h,B.E.prod H.read,B.st.append D hf,B.c.stack d hc,a⟩

lemma splice_low {g : Word} {H : Place K h} {d : Dial K (period h)}
    {D' : Station H.read g} {hc : B.n.Coprime (period h)} {hf : IsCoprime B.f g}
    {a : Fin (width e) → B.R × K} :
    Below B (splice B g H d D' hc hf a) := by
  refine ⟨dvd_mul_right ..,fun hx => congrArg Prod.fst hx,fun hx => ?_⟩
  exact (Prod.isUnit_iff.mp hx).1

lemma splice_high {g : Word} {H : Place K h} {d : Dial K (period h)}
    {D' : Station H.read g} {hc : B.n.Coprime (period h)} {hf : IsCoprime B.f g}
    {a : Fin (width e) → B.R × K} :
    Beneath H.read d (splice B g H d D' hc hf a) := by
  refine ⟨dvd_mul_left ..,fun hx => congrArg Prod.snd hx,fun hx => ?_⟩
  exact (Prod.isUnit_iff.mp hx).2

lemma splice_tag {g : Word} {H : Place K h} {d : Dial K (period h)}
    {D' : Station H.read g} {hc : B.n.Coprime (period h)} {hf : IsCoprime B.f g}
    {a : Fin (width e) → B.R × K} (j : Tags e) :
    H.read (tag (splice B g H d D' hc hf a).θ j) = tag (Prod.snd ∘ a) j := by
  rw [← second_tag a j]
  exact congrArg Prod.snd ((splice B g H d D' hc hf a).encoded j)

lemma attach (z : Active B T) {g : Word} (hg : Irreducible g) (ht : g ∈ Power.reserve B.height)
    (hm : 2^(505*e) ≤ g.natDegree) (hn : g.natDegree ≤ 2^(507*e))
    (hf : IsCoprime B.f g) (hc : B.n.Coprime (period g.natDegree))
    (hb : B.height + g.natDegree ≤ 2 * scale e) :
    ∃ (C : Base e) (W : High), Step B C W ∧ C.f = B.f * g ∧ W.h = g.natDegree ∧
      Erdos749.Reed.Safe C.E (Power.reserve C.height) ∧
      deficit C.R ≤ spent T + Scale.error W.h ∧
      Bright (Power.reserve C.height) e C.f (spent T + Scale.error W.h) C.E C.a := by
  obtain ⟨K,_,_,H,D,⟨d⟩⟩ := field_chart hg
  have he := z.start
  have hh : e ≤ g.natDegree :=
    Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_right (by decide)
      (show e ≤ 505*e by omega)).trans hm)
  have hz : (B.f*g).natDegree = B.height + g.natDegree :=
    natDegree_mul B.st.monic.ne_zero hg.ne_zero
  have hu : 256 * precision e ≤ g.natDegree :=
    (Nat.mul_le_mul_left _ (prec_mono (Nat.le_succ e))).trans ((precision_small he).trans hm)
  have hw : B.depth + (B.f*g).natDegree/2 - B.height +
      (B.depth + (B.f*g).natDegree/2 - B.height) ≤ g.natDegree := by
    rw [Base.depth,hz]; omega
  have hU := field_safe D hg ht
  have hs : Erdos749.Reed.Safe (B.E.prod H.read) (Power.reserve (B.f*g).natDegree) := by
    intro P hP hn
    have hu : P ∉ Power.reserve B.height :=
      fun hh => hn (reserve_mono (by omega : B.height ≤ (B.f*g).natDegree) hh)
    exact Prod.isUnit_iff.mpr ⟨z.safe P hP hu,hU P hP hu⟩
  have hδ := (deficit_prod B.R K).trans (add_le_add z.loss (field_deficit D.volume).le)
  obtain ⟨a,ha,_,hp⟩ := land he (reserve_clean _) (B.st.append D hf) hs hδ
    (by rw [hz]; exact z.lo.trans (Nat.le_add_right ..))
    (by rw [hz]; exact hb.trans (scale_next _)) D.volume hu hw
  let W : High := ⟨K,g.natDegree,H,d,D.volume,by omega⟩
  let C := splice B g H d D hc hf a
  refine ⟨C,W,⟨splice_low,splice_high,rfl,hz,hm,hn,hc,?_,?_,?_⟩,rfl,rfl,hs,hδ,ha⟩
  · obtain ⟨u,v,he⟩ := hf
    change H.read B.f ≠ 0
    intro hz
    have := congrArg H.read he
    simp [hz,(D.kernel _).mpr dvd_rfl] at this
  · intro P hP
    exact (barn_safe hU hP).ne_zero
  · have hh' : W.ξ C = fun j => (tag (Prod.snd ∘ a) j)⁻¹ :=
      funext fun j => congrArg Inv.inv (splice_tag (d:=d) (D':=D) (hc:=hc) (hf:=hf) (a:=a) j)
    rw [hh']
    exact hp

end Erdos749.Sound
