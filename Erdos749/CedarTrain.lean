import Erdos749.CedarEvent

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {c : Config} {S T : Shell c} {l u v : Leaf} {p q : Rod} {U V : Bars}
  {a b d e f g h i j k m n r s t w x y z R H L N M : ℕ}

/-! Each mature skeleton leaf carries a list of labelled checks. -/

def Built (b : ℕ) (U : Bars) := ∀ p ∈ U, ∃ q : Rod, p = q.join (root b)

lemma Built.scale (U : Bars) (hs : Dyad s) (hb : Dyad b) (h : b ≤ s) :
    Built b (Cedar.scale U (root s)) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  obtain ⟨u,hu⟩ := root_chain hb hs h
  exact ⟨q.join u,by rw [hu,Rod.join_assoc]⟩

lemma Built.dvd (h : Built b U) (hb : Dyad b) (hp : p ∈ U) : b ∣ p.size := by
  obtain ⟨q,rfl⟩ := h p hp
  rw [Rod.join_size,root_size hb]
  exact dvd_mul_left _ _

lemma Built.down (h : Built b U) (hb : Dyad b) (hs : Dyad s) (hle : s ≤ b) :
    Built s U := by
  intro p hp
  obtain ⟨q,rfl⟩ := h p hp
  obtain ⟨u,hu⟩ := root_chain hs hb hle
  exact ⟨q.join u, by rw [hu,Rod.join_assoc]⟩

namespace Plan

variable (P : Plan c)

def train (S : Shell c) (s : ℕ) (l : Leaf) :=
  scale (P.code.stage (l.b/s) (P.phase S s l)) (root s)

def plot (S : Shell c) (l : Leaf) : Bars :=
  if h : ∃ s, S.b ≤ s ∧ Fuse c s l then P.train S h.choose l else [root l.b]

lemma fuse (hf : Fuse c s l) (hb : S.b ≤ s) : P.plot S l = P.train S s l := by
  have he : ∃ s, S.b ≤ s ∧ Fuse c s l := ⟨s,hb,hf⟩
  rw [plot,dite_eq_left he,fuse_unique he.choose_spec.2 hf]

lemma ground (hb : l.b ≤ S.b) : P.plot S l = [root l.b] := by
  have he : ¬∃ s, S.b ≤ s ∧ Fuse c s l := by
    rintro ⟨s,hs,hf⟩
    exact hf.wide.not_ge (hb.trans hs)
  rw [plot,dite_eq_right he]

lemma branch (hl : l ∈ S.leaves) (hb : S.b < l.b) :
    ∃ s, S.b ≤ s ∧ Fuse c s l ∧ tick s l ≤ 2*S.n := by
  rcases (Canopy.in_leaves.mp hl).1 with ⟨_,_,hh,_⟩|⟨s,hf,he⟩
  · omega
  · exact ⟨s,le_of_not_gt fun h => hb.not_ge (hf.width.trans (hf.power.jump S.base h)),hf,he⟩

lemma plot_width (hl : l ∈ S.leaves) : width (P.plot S l) = l.b := by
  rcases (leaf_min hl).eq_or_lt with he|he
  · rw [P.ground he.ge,width_single,← he,root_size S.base.dyad]
  obtain ⟨s,hs,hf,-⟩ := branch hl he
  obtain ⟨h1,h2⟩ := fuse_count hf
  rw [P.fuse hf hs,train,scale_width,P.code.weight (by omega) (h2.trans_eq P.pow),
    root_size hf.power.dyad,fuse_size hf]

lemma built (hl : l ∈ S.leaves) : Built S.b (P.plot S l) := by
  rcases (leaf_min hl).eq_or_lt with he|he
  · rw [P.ground he.ge,← he]
    intro p hp
    exact ⟨.dot,List.mem_singleton.mp hp⟩
  obtain ⟨s,hs,hf,-⟩ := branch hl he
  rw [P.fuse hf hs]
  exact Built.scale _ hf.power.dyad S.base.dyad hs

lemma mature (hf : Fuse c s l) (hb : S.b ≤ s) (he : 2*l.stop+18*s ≤ 2*S.n) :
    P.plot S l = scale (P.code.pay (l.b/s)) (root s) := by
  obtain ⟨h1,h2⟩ := fuse_count hf
  have hh := P.phase_done hf.power.pos he
  rw [P.fuse hf hb,train,(P.code.stages (by omega) (h2.trans_eq P.pow)).stop _ hh]

lemma final (hl : l ∈ S.leaves) (hs : c.tower l.b) (hh : l.stop+l.b ≤ S.n) :
    P.plot S l = [root l.b] := by
  rcases (leaf_min hl).eq_or_lt with he|he
  · exact P.ground he.ge
  obtain ⟨s,hb,hf,-⟩ := branch hl he
  have hw : l.b = c.H*s := le_antisymm hf.width (hf.power.jump hs hf.wide)
  have hc : 32*s ≤ l.b := (Nat.mul_le_mul_right _ c.high).trans_eq hw.symm
  rw [P.mature hf hb (by omega),hw,Nat.mul_div_cancel _ hf.power.pos,
    root_mul c.dy hf.power.dyad,P.pow,root_pow,P.code.full]
  rfl

lemma moved (hf : Fuse c s l) (hs : S.b ≤ s) (hle : T.n ≤ S.n)
    (hgap : (2*S.n-2*T.n)*P.speed ≤ s) :
    Move P.L (P.plot T l) (P.plot S l) ∧ (P.plot T l = P.plot S l ∨ P.Event T S l) := by
  rw [P.fuse hf ((Shell.mono hle).trans hs),P.fuse hf hs,train,train]
  obtain ⟨h1,h2⟩ := fuse_count hf
  obtain ⟨ha,hb⟩ := P.phase_one (l:=l) hf.power.pos hle hgap
  have hw := P.code.stages (by omega) (h2.trans_eq P.pow)
  rcases ha.eq_or_lt with he|he
  · rw [he]; exact ⟨.inl rfl,.inl rfl⟩
  rcases lt_or_ge (P.phase T s l) P.steps with hi|hi
  · refine ⟨?_,.inr ⟨s,_,hf,hi,hgap,?_,(P.phase_iff hf.power.pos).mp he⟩⟩
    · rw [show P.phase S s l = P.phase T s l+1 by omega]
      exact (hw.move _).scale _
    · exact lt_of_not_ge (fun h => (lt_irrefl _) ((P.phase_iff hf.power.pos).mpr h))
  · rw [hw.stop _ hi,hw.stop _ (hi.trans he.le)]
    exact ⟨.inl rfl,.inl rfl⟩

end Plan

end Erdos749.Cedar
