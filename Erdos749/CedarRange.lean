import Erdos749.CedarPrint

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {c : Config} {S T : Shell c} {l u v : Leaf} {b' q q' w' : Rod} {U V : Bars}
  {a b d e f g h i j k m n r s t w x y z R H L N M : ℕ}

variable {p : ℕ} [Fact p.Prime] {X Y W : Finset (Tape p)}
  {α β : ZMod p} {D : ℕ} {x' y' : Tape p}

/-! The whole shell is a sheet over every earlier base. The owner
of each coordinate is remembered for adaptive freezing. -/

variable {P : Plan c}

def Owned (S : Shell c) (F : Finset (Form p)) :=
  ∀ f ∈ F, ∃ l ∈ S.leaves, Local l f

theorem Plan.sheet (P : Plan c) (hc : Cut S a) (ha : a ≤ S.n)
    (hd : Dyad d) (hb : d ≤ S.b) (p : ℕ) [Fact p.Prime] :
    ∃ F, Sheet (root d) ⟨0,a⟩ (P.raw S (p:=p)) F ∧ Owned S F := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    rcases Nat.eq_zero_or_pos a with rfl|ha'
    · exact ⟨∅,Sheet.empty ..,by simp [Owned]⟩
    obtain ⟨l,hl,he,hc',-⟩ := rightmost hc ha' ha
    obtain ⟨hl,hh⟩ := before_iff.mp hl
    obtain ⟨F,hF,hF'⟩ := ih l.a hh hc' (hh.le.trans ha)
    obtain ⟨G,hG⟩ := (P.raw_marks (p:=p) hl).sheet
      (q:=root d) ((P.built hl).down S.base.dyad hd hb)
    rw [P.plot_width hl] at hG
    have hg : Sheet (root d) l (P.raw S (p:=p)) G := hG
    refine ⟨_,hF.merge hg (by simp [Meets,Leaf.stop] at he ⊢;exact he),?_⟩
    intro f hf
    rcases mem_union.mp hf with h|h
    · exact hF' _ h
    · exact ⟨_,hl,hg.localize f h⟩

theorem Plan.whole (P : Plan c) (S : Shell c) (hd : Dyad d) (hb : d ≤ S.b)
    (p : ℕ) [Fact p.Prime] :
    ∃ F, Sheet (root d) ⟨0,S.n⟩ (P.raw S (p:=p)) F ∧ Owned S F :=
  P.sheet (fun _ hl _ => leaf_all hl) le_rfl hd hb p

/-- At the unequal-length stage, the longer input is a data sum
minus a word which is zero in the excess coordinates. -/
def Quiet (l u : Leaf) (x : Tape p) : Prop := ∀ i, l.stop ≤ i → i < u.stop → x i = 0

def First (l u : Leaf) := l.a = u.a ∧ l.stop ≤ u.stop

lemma Across.extend {I : Type} {A : I → Tape p} {V : Submodule (Sky p) (I → Sky p)}
    (h : Across q l A V) (he : First l u) (hd : q.size ∣ l.b) (hx : ∀ i, Quiet l u (A i)) :
    Across q u A V := by
  intro a ha hm hh
  rw [← he.1] at ha hm
  rcases lt_or_ge a l.stop with hl|hl
  · have hw := Orchard.gap hm hd (show a-l.a < l.b by unfold Leaf.stop at hl; omega)
    exact h a ha hm (by unfold Leaf.stop; omega)
  · convert V.zero_mem using 1
    ext i
    change scan q _ = 0
    rw [← scan_zero q (p:=p)]
    apply scan_iff.mpr
    intro j hj
    rw [clip_at _ _ hj,hx i _ (by omega) (by omega),Pi.zero_apply]

lemma Across.shrink {I : Type} {A : I → Tape p} {V : Submodule (Sky p) (I → Sky p)}
    (h : Across q u A V) (he : First l u) : Across q l A V := by
  intro a ha hm hh
  rw [he.1] at ha hm
  exact h a ha hm (hh.trans he.2)

end Erdos749.Cedar
