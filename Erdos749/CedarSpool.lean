import Erdos749.CedarWalk

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {a b c d e f g h i j k l m n q r s t u v w x y z R H L N M : ℕ}

/-! Pay for one path in a factor tree while consuming a prefix.
Unopened branches remain single labels. -/

variable {U V : Bars} {B : ℕ} {p : Rod}

structure Reel (L B t : ℕ) (U : Bars) (F : ℕ → Bars) : Prop where
  start : F 0 = U
  stop : F (width U) = []
  many : ∀ i, (F i).length ≤ B
  unwind : ∀ i < width U, Route L B t (F i) (.dot :: F (i+1))

def Spool (L B t : ℕ) (U : Bars) := ∃ F, Reel L B t U F

namespace Spool

lemma pad (h : Spool L B t U) (hb : B ≤ b) (ht : t ≤ s) : Spool L b s U := by
  obtain ⟨F,hF⟩ := h
  exact ⟨F,hF.start,hF.stop,fun i => (hF.many i).trans hb,
    fun i hi => (hF.unwind i hi).pad hb ht⟩

lemma nil : Spool L B t [] :=
  ⟨fun _ => [],rfl,rfl,fun _ => Nat.zero_le _,fun _ hi => by simp at hi⟩

lemma dot : Spool L 1 0 [.dot] := by
  refine ⟨fun i => if i = 0 then [.dot] else [],by simp,by simp [Rod.size],
    fun _ => by split <;> simp,?_⟩
  intro i hi
  simp [Rod.size] at hi
  subst i
  exact Route.idle le_rfl

lemma append (h : Spool L a t U) (g : Spool L b t V)
    (hu : a+V.length ≤ B) (hv : b ≤ B) : Spool L B t (U++V) := by
  obtain ⟨F,hF⟩ := h
  obtain ⟨G,hG⟩ := g
  let R (i : ℕ) := if i ≤ width U then F i ++ V else G (i-width U)
  have he (i) (hi : width U ≤ i) : R i = G (i-width U) := by
    rcases hi.eq_or_lt with rfl|h'
    · simp [R,hF.stop,hG.start]
    · simp [R,h'.not_ge]
  refine ⟨R,by simp [R,hF.start],?_,?_,?_⟩
  · rw [width_append,he _ (by omega),Nat.add_sub_cancel_left,hG.stop]
  · intro i
    unfold R
    split
    · rw [List.length_append]; have := hF.many i; omega
    · exact (hG.many _).trans hv
  · intro i hi
    rw [width_append] at hi
    rcases lt_or_ge i (width U) with hj|hj
    · have hh := ((hF.unwind i hj).book [] V).pad (b:=B) (by simpa) le_rfl
      simpa [R,hj.le,show i+1 ≤ width U from hj] using hh
    · rw [he i hj,he (i+1) (by omega),show i+1-width U=i-width U+1 by omega]
      exact (hG.unwind _ (by omega)).pad hv le_rfl

lemma several (h : Spool L (1+b) t [p]) (k : ℕ) :
    Spool L (k+b) t (List.replicate k p) := by
  induction k with
  | zero => exact nil
  | succ k ih =>
    rw [List.replicate_succ]
    exact append (U:=[p]) h ih (by simp; omega) (by omega)

lemma node (hk : 2 ≤ k) (hk' : k ≤ L) (h : Spool L (1+L*t) t [p]) :
    Spool L (1+L*(t+1)) (t+1) [.node k hk p] := by
  let U := [Rod.node k hk p]
  let V := List.replicate k p
  have hh : Move L U V := .inr ⟨[],[],[.node k hk .dot],List.replicate k .dot,p,
    by simp [Rod.size],by simpa [Rod.size] using hk',by simp [U,scale,Rod.join],
    by simp [V,scale,Rod.join]⟩
  obtain ⟨F,hF⟩ := h.several k
  let R (i : ℕ) := if i = 0 then U else F i
  have hw : width U = width V := hh.width
  have hp : 0 < width U := by simp [U]; exact Rod.pos _
  have hb : k+L*t ≤ 1+L*(t+1) := by rw [mul_add,mul_one]; omega
  refine ⟨R,by simp [R,U],?_,?_,?_⟩
  · change R (width U) = []
    unfold R
    rw [ite_eq_right hp.ne',hw,hF.stop]
  · intro i
    unfold R; split
    · simp [U]
    · exact (hF.many i).trans hb
  · change ∀ i < width U, _
    rw [hw]
    intro i hi
    have hu := (hF.unwind i hi).pad hb le_rfl
    cases i with
    | zero =>
      have hj := Route.single hh (B:=1+L*(t+1)) (by simp [U]) (by simp [V];omega)
      rw [hF.start] at hu
      simpa [R,add_comm 1] using hj.chain hu
    | succ i =>
      exact hu.pad le_rfl (Nat.le_succ _)

lemma label (hu : p.bounded L) : Spool L (1+L*p.depth) p.depth [p] := by
  induction p with
  | dot => simpa [Rod.depth] using (dot (L:=L))
  | node k hk p ih => exact node hk hu.1 (ih hu.2)

lemma bundle (h : Spells L B n U) (hn : n ≤ 2^t) :
    Spool L (U.length+L*t) t U := by
  have h1 := h.good
  have h2 := h.depth hn
  clear h
  induction U with
  | nil => exact nil
  | cons p U ih =>
    have hh := h2 p (by simp)
    have hu := (label (h1 p (by simp))).pad (Nat.add_le_add_left (Nat.mul_le_mul_left _ hh) _) hh
    have hv := ih (fun q hq => h1 q (by simp [hq])) (fun q hq => h2 q (by simp [hq]))
    exact append (U:=[p]) hu hv (by simp; omega) (by simp)

end Spool

end Erdos749.Cedar
