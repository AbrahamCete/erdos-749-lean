import Erdos749.CedarSeam

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {c : Config} {S T : Shell c} {l u v : Leaf} {p q : Rod} {U V : Bars}
  {a b d e f g h i j k m n r s t w x y z R H L N M : ℕ}

/-! Only an event can change a labelled partition, even if the
underlying skeleton has joined two of its leaves in the meantime. -/

variable {P : Plan c}

structure Bridge (P : Plan c) (T S : Shell c) (d a : ℕ) : Prop extends Frame T S d a where
  pace : (2*S.n-2*T.n)*P.speed ≤ d
  deep : a = 0 ∨ a+d ≤ T.n

def Origin (P : Plan c) (T : Shell c) (l : Leaf) (U : Bars) :=
  (l ∈ T.leaves ∧ U = P.plot T l) ∨ ∃ s, Fuse c s l ∧
    stem l s ∈ T.leaves ∧ tip l s ∈ T.leaves ∧ U = P.plot T (stem l s) ++ P.plot T (tip l s)

lemma Bridge.unchanged (h : Bridge P T S d a) (hl : l ∈ S.before a) (ht : l ∈ T.leaves) :
    Move P.L (P.plot T l) (P.plot S l) ∧ (P.plot T l = P.plot S l ∨ P.Event T S l) := by
  obtain ⟨hl,ha⟩ := before_iff.mp hl
  have he : a+d ≤ T.n := by have := h.deep; omega
  have hw := Canopy.mature ht h.tower ha h.div (.inr he)
  rcases hw.eq_or_lt with hw|hw
  · have hh := h.cut _ hl ha
    have hh' : l.stop+l.b ≤ T.n := by omega
    rw [P.final ht (hw ▸ h.tower) hh',P.final hl (hw ▸ h.tower) (hh'.trans h.le)]
    exact ⟨.inl rfl,.inl rfl⟩
  obtain ⟨s,hb,hf,-⟩ := Plan.branch hl (h.base.trans_lt hw)
  have hd : d ≤ s := le_of_not_gt fun hs =>
    hw.not_ge (hf.width.trans (hf.power.jump h.tower hs))
  exact P.moved hf hb h.le (h.pace.trans hd)

lemma stem_count (hf : Fuse c s l) : (stem l s).b/s = l.b/s-1 := by
  have he : (stem l s).b = (l.b/s-1)*s := by
    change l.b-s = _
    rw [Nat.sub_mul,one_mul,fuse_size hf]
  rw [he,Nat.mul_div_cancel _ hf.power.pos]

lemma Plan.prior_stem (P : Plan c) (hf : Fuse c s l) (hb : T.b ≤ s)
    (ht : stem l s ∈ T.leaves) (he : l.stop+8*s ≤ T.n) :
    P.plot T (stem l s) = scale (P.code.pay (l.b/s-1)) (root s) := by
  obtain ⟨-,hh,-,-,hw⟩ := pieces hf
  rw [← stem_count hf]
  rcases hw.eq_or_lt with hw|hw
  · rw [P.final ht (hw ▸ hf.power) (by omega),← hw,Nat.div_self hf.power.pos,P.code.singleton]
    rfl
  · exact P.mature (stem_fuse hf hw) hb (by omega)

lemma Bridge.changed (h : Bridge P T S d a) (hu : l ∈ altered T S a) :
    ∃ U, Origin P T l U ∧ Move P.L U (P.plot S l) ∧ (U = P.plot S l ∨ P.Event T S l) := by
  obtain ⟨s,hs,hf,ht,he⟩ := h.change hu
  obtain ⟨hb,hn⟩ := altered_iff.mp hu
  obtain ⟨hl,-⟩ := before_iff.mp hb
  have hw := h.pace.trans hs
  have hh : l.stop+8*s ≤ T.n := by
    have hp := (Nat.le_mul_of_pos_right _ P.sp).trans hw
    omega
  have hbs := h.base.trans hs
  obtain ⟨h1,h2⟩ := previous h.le hl hn hf hbs hh
  refine ⟨_,.inr ⟨s,hf,h1,h2,rfl⟩,?_⟩
  have htip : (tip l s).stop + (tip l s).b ≤ T.n := by
    rw [(pieces hf).1]; change l.stop+s ≤ _; omega
  have hz : P.phase T s l = 0 := by
    rw [Plan.phase,tick,Nat.sub_eq_zero_of_le ht.le,zero_mul,zero_add]
    exact Nat.div_eq_of_lt (by have := hf.power.pos; omega)
  obtain ⟨hi,hj⟩ := fuse_count hf
  have hs' := (P.code.stages (by omega) (hj.trans_eq P.pow)).start
  have h0 : P.plot T l = scale (P.code.prior (l.b/s)) (root s) := by
    rw [P.fuse hf ((Shell.mono h.le).trans hbs),Plan.train,hz,hs']
  have hm := P.moved hf hbs h.le hw
  rw [h0] at hm
  rw [P.prior_stem hf ((Shell.mono h.le).trans hbs) h1 hh,P.final h2 hf.power htip]
  simpa [Code.prior,scale,Rod.join,tip] using hm

theorem Bridge.compare (h : Bridge P T S d a) (hl : l ∈ S.before a) :
    ∃ U, Origin P T l U ∧ Move P.L U (P.plot S l) ∧ (U = P.plot S l ∨ P.Event T S l) := by
  by_cases ht : l ∈ T.leaves
  · exact ⟨_,.inl ⟨ht,rfl⟩,h.unchanged hl ht⟩
  · exact h.changed (altered_iff.mpr ⟨hl,ht⟩)

end Erdos749.Cedar
