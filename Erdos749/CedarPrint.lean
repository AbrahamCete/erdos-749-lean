import Erdos749.CedarSheet

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {c : Config} {S T : Shell c} {l u v : Leaf} {b' q q' w' : Rod} {U V : Bars}
  {a b d e f g h i j k m n r s t w x y z R H L N M : ℕ}

variable {p : ℕ} [Fact p.Prime] {X Y W : Finset (Tape p)}
  {α β : ZMod p} {D : ℕ} {x' y' : Tape p}

/-! Concatenation of labels and homogeneous raw check maps. -/

variable {Q : Tape p → Tape p}

def Marks (Q : Tape p → Tape p) : ℕ → Bars → Prop
  | _, [] => True
  | a, q::U => Chart Q a q ∧ Marks Q (a+q.size) U

def render (x : Tape p) (i : ℕ) : ℕ → Bars → ZMod p
  | _,[] => 0
  | a,q::U => if i < a+q.size then parabola q (clip a q.size x) (i-a)
    else render x i (a+q.size) U

lemma render_marks (he : ∀ (x : Tape p) i, a ≤ i → i < a+width U →
    Q x i = render x i a U) : Marks Q a U := by
  induction U generalizing a with
  | nil => trivial
  | cons q U ih =>
    rw [Marks]
    constructor
    · intro x
      apply word_ext (clip_mem ..) (parabola_mem ..)
      intro i hi
      rw [clip_at _ _ hi,he x (a+i) (by omega) (by rw [width_cons]; omega),render,
        ite_eq_left (by omega),Nat.add_sub_cancel_left]
    · apply ih
      intro x i hi hh
      rw [he x i (by omega) (by rw [width_cons]; omega),render,ite_eq_right (by omega)]

lemma marks_append : Marks Q a (U++V) ↔ Marks Q a U ∧ Marks Q (a+width U) V := by
  induction U generalizing a with
  | nil => simp [Marks]
  | cons q U ih => simp only [List.cons_append,Marks,ih,width_cons,add_assoc,and_assoc]

lemma Marks.merge (hu : Marks Q a U) (hv : Marks Q (a+width U) V) : Marks Q a (U++V) :=
  marks_append.mpr ⟨hu,hv⟩

lemma Marks.eq (h : Marks Q a U) (he : clip a (width U) x' = clip a (width U) y') :
    clip a (width U) (Q x') = clip a (width U) (Q y') := by
  induction U generalizing a with
  | nil => simp [clip_eq]
  | cons q U ih =>
    obtain ⟨hq,hU⟩ := h
    rw [clip_eq,width_cons] at he ⊢
    intro i hi
    rcases lt_or_ge i q.size with hj|hj
    · have hh : clip a q.size x' = clip a q.size y' :=
        clip_eq.mpr (fun k hk => he k (by omega))
      exact clip_eq.mp (by rw [hq x',hq y',hh] :
        clip a q.size (Q x') = clip a q.size (Q y')) i hj
    · have hh : clip (a+q.size) (width U) x' = clip (a+q.size) (width U) y' := by
        apply clip_eq.mpr
        intro k hk
        rw [add_assoc]; exact he _ (by omega)
      have hh' := clip_eq.mp (ih hU hh) (i-q.size) (by omega)
      rwa [show a+q.size+(i-q.size)=a+i by omega] at hh'

def Over (b : Rod) (U : Bars) := ∀ p ∈ U, ∃ q : Rod, p = q.join b

lemma Marks.sheet (h : Marks Q a U) (ho : Over q U) :
    ∃ F, Sheet q ⟨a,width U⟩ Q F := by
  induction U generalizing a with
  | nil => exact ⟨_,Sheet.empty ..⟩
  | cons u U ih =>
    obtain ⟨w,rfl⟩ := ho u (by simp)
    obtain ⟨hu,hU⟩ := h
    obtain ⟨F,hF⟩ := ih hU (fun p hp => ho p (List.mem_cons_of_mem _ hp))
    exact ⟨_,hu.sheet.merge hF (by simp [Meets,Leaf.stop,add_assoc])⟩

namespace Plan

variable (P : Plan c)

def raw (S : Shell c) (x : Tape p) : Tape p := fun i =>
  ∑ l ∈ S.leaves, if l.Hit i then render x i l.a (P.plot S l) else 0

lemma raw_marks (hl : l ∈ S.leaves) : Marks (P.raw S (p:=p)) l.a (P.plot S l) := by
  apply render_marks
  intro x i ha he
  rw [P.plot_width hl] at he
  have hh : l.Hit i := ⟨ha,he⟩
  rw [raw,sum_eq_single_of_mem l hl,ite_eq_left hh]
  exact fun u hu hn => ite_eq_right (fun hi => hn (S.apart hu hl hi hh))

lemma raw_mem (S : Shell c) (x : Tape p) : P.raw S x ∈ words p S.n := by
  rw [in_words]
  intro i hi
  exact sum_eq_zero fun l hl => ite_eq_right
    (fun hx => hi.not_gt (hx.2.trans_le (leaf_all hl)))

lemma raw_take (hl : l ∈ S.leaves) (he : l.take x' = l.take y') :
    l.take (P.raw S x') = l.take (P.raw S y') := by
  have hh := (P.raw_marks (p:=p) hl).eq (x':=x') (y':=y')
  rw [P.plot_width hl] at hh
  exact hh he

lemma origin (ho : Origin P T l U) : Marks (P.raw T (p:=p)) l.a U := by
  rcases ho with ⟨hl,rfl⟩|⟨s,hf,hs,ht,rfl⟩
  · exact P.raw_marks hl
  · apply (P.raw_marks hs).merge
    rw [P.plot_width hs]
    exact P.raw_marks ht

end Plan

end Erdos749.Cedar
