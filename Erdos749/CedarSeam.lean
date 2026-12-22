import Erdos749.CedarCensus

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {c : Config} {S T : Shell c} {l u v : Leaf} {p q : Rod} {U V : Bars}
  {a b d e f g h i j k m n r s t w x y z R H L N M : ℕ}

/-! Just after a new skeleton merge, the old maximal leaves in that
interval are exactly its previous prefix and its last full cell. -/

def stem (l : Leaf) (s : ℕ) : Leaf := ⟨l.a,l.b-s⟩
def tip (l : Leaf) (s : ℕ) : Leaf := ⟨(stem l s).stop,s⟩

lemma pieces (hf : Fuse c s l) :
    (tip l s).stop = l.stop ∧ (stem l s).stop+s = l.stop ∧
    (stem l s).Inside l ∧ (tip l s).Inside l ∧ s ≤ (stem l s).b := by
  have he := Orchard.gap (dvd_refl s) hf.step hf.wide
  unfold Leaf.Inside tip stem Leaf.stop
  dsimp; omega

lemma ready_unit (hs : c.tower l.b) (hd : l.b ∣ l.a) (he : l.stop+l.b ≤ S.n) :
    Ready S l := by
  have hx := aged (S:=S) hs (a:=l.stop) (i:=l.a)
    (Nat.lt_add_of_pos_right hs.pos) (dvd_add hd dvd_rfl) (.inr he)
  have he' : locate l.b l.a = l := by
    unfold locate
    rw [Nat.mul_div_cancel' hd]
  rwa [he'] at hx

lemma stem_fuse (hf : Fuse c s l) (h : s < (stem l s).b) : Fuse c s (stem l s) :=
  ⟨hf.power,hf.base,Nat.dvd_sub hf.step dvd_rfl,h,
    (Nat.sub_le _ _).trans hf.width⟩

lemma stem_ready (hf : Fuse c s l) (he : l.stop+8*s ≤ T.n) :
    Ready T (stem l s) := by
  obtain ⟨-,hh,-,-,hw⟩ := pieces hf
  rcases hw.eq_or_lt with hw|hw
  · exact ready_unit (hw ▸ hf.power) (by rw [← hw]; exact hf.start) (by omega)
  · exact .inr ⟨s,stem_fuse hf hw,by omega⟩

lemma tip_ready (hf : Fuse c s l) (he : l.stop+8*s ≤ T.n) :
    Ready T (tip l s) := by
  have hw : s ∣ (stem l s).stop := dvd_add hf.start (Nat.dvd_sub hf.step dvd_rfl)
  exact ready_unit (l:=tip l s) hf.power hw (by
    rw [(pieces hf).1]
    change l.stop+s ≤ _; omega)

lemma earlier (h : T.n ≤ S.n) (hl : l ∈ S.leaves) (hn : l ∉ T.leaves)
    (hf : Fuse c s l) (hs : S.b ≤ s) (hu : Ready T u) (hi : u.Inside l)
    (hw : s ≤ u.b) (he : u.stop = l.stop ∨ l.b ≤ u.b+s) :
    u ∈ T.leaves := by
  refine Canopy.in_leaves.mpr ⟨hu,fun v hv huv => ?_⟩
  have hvl := absorbs hl (hv.mono h) (huv.hit hu.left) (hi.hit hu.left)
  have hlv : v ≠ l := fun e => hn (already h hl (e ▸ hv))
  by_contra hn'
  have hg := hw.trans_lt (huv.strict hn')
  obtain ⟨t,hg'⟩ : ∃ t, Fuse c t v := by
    rcases hv with ⟨_,_,ht,_⟩ | ⟨t,hg',_⟩
    · exact False.elim (hg.not_ge (ht.trans ((Shell.mono h).trans hs)))
    · exact ⟨_,hg'⟩
  have ht : t = s := by
    rcases lt_trichotomy t s with hlt | hlt | hlt
    · exact False.elim (hg.not_ge (hg'.width.trans (hg'.power.jump hf.power hlt)))
    · exact hlt
    · exact False.elim (hg'.wide.not_ge
        (hvl.length.trans (hf.width.trans (hf.power.jump hg'.power hlt))))
  subst t
  have ha := hg'.span.same_start hf.span (huv.hit hu.left) (hi.hit hu.left)
  have hh := Orchard.gap hg'.step hf.step (hvl.strict hlv)
  have hp := hf.power.pos
  have hx := huv.strict hn'
  have hy := huv.2
  unfold Leaf.stop at he hy
  omega

lemma previous (h : T.n ≤ S.n) (hl : l ∈ S.leaves) (hn : l ∉ T.leaves)
    (hf : Fuse c s l) (hs : S.b ≤ s) (he : l.stop+8*s ≤ T.n) :
    stem l s ∈ T.leaves ∧ tip l s ∈ T.leaves := by
  obtain ⟨hh,-,ha,hb,hc⟩ := pieces hf
  exact ⟨earlier h hl hn hf hs (stem_ready hf he) ha hc
    (.inr (by unfold stem; dsimp; omega)),
    earlier h hl hn hf hs (tip_ready hf he) hb le_rfl (.inl hh)⟩

end Erdos749.Cedar
