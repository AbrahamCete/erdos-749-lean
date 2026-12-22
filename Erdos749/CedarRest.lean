import Erdos749.CedarSpool

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {a b c d e f g h i j k l m n q r s t u v w x y z R H L N M : ℕ}

/-! Idle work tapes are compressed. Only the tape undergoing a
transition needs the larger scratch allowance. -/

variable {U V : Bars} {B S : ℕ} {p : Rod}

lemma Route.scale (h : Route L B t U V) (q : Rod) :
    Route L B t (Cedar.scale U q) (Cedar.scale V q) := by
  obtain ⟨P,hP⟩ := h
  exact ⟨fun i => Cedar.scale (P i) q,by rw [hP.start],fun i hi => by rw [hP.stop _ hi],
    fun i => by simpa using hP.many i,fun i => (hP.move i).scale q⟩

structure CompactReel (L B S t : ℕ) (U : Bars) (F : ℕ → Bars) : Prop where
  start : F 0 = U
  stop : F (width U) = []
  many : ∀ i, (F i).length ≤ B
  unwind : ∀ i < width U, Route L S t (F i) (.dot :: F (i+1))

def Run (L B S t : ℕ) (U : Bars) := ∃ F, CompactReel L B S t U F

namespace Run

lemma pad (h : Run L B S t U) (hb : B ≤ b) (hs : S ≤ d) (ht : t ≤ s) : Run L b d s U := by
  obtain ⟨F,hF⟩ := h
  exact ⟨F,hF.start,hF.stop,fun i => (hF.many i).trans hb,
    fun i hi => (hF.unwind i hi).pad hs ht⟩

lemma nil : Run L B S t [] :=
  ⟨fun _ => [],rfl,rfl,fun _ => Nat.zero_le _,fun _ hi => by simp at hi⟩

def numeral (m : ℕ) : Bars := if h : 2 ≤ m then [.node m h .dot]
  else if m = 1 then [.dot] else []

@[simp] lemma width_numeral (m : ℕ) : width (numeral m) = m := by
  unfold numeral
  split
  · simp [Rod.size]
  · split <;> simp [Rod.size] <;> omega

lemma many_numeral (m : ℕ) : (numeral m).length ≤ 1 := by
  unfold numeral; split
  · simp
  · split <;> simp

lemma atom (hp : p.size ≤ L) : Run L 1 2 1 [p] := by
  let F (i : ℕ) := if i = 0 then [p] else numeral (p.size - i)
  have he (i : ℕ) : width (F i) = p.size - i := by
    unfold F; split
    · simp_all
    · simp
  refine ⟨F,by simp [F],by simp [F,p.pos.ne',numeral],fun i => ?_,fun i hi => ?_⟩
  · unfold F; split
    · simp
    · exact many_numeral _
  · rw [width_single] at hi
    apply Route.single
    · apply local_move
      · rw [width_cons,he,he,Rod.size]; omega
      · rw [he]; omega
    · unfold F; split
      · simp
      · exact (many_numeral _).trans (by decide)
    · simpa [F] using Nat.succ_le_succ (many_numeral (p.size - (i+1)))

lemma append (h : Run L a c t U) (g : Run L b d t V)
    (hu : a+V.length ≤ B) (hv : b ≤ B)
    (hs : c+V.length ≤ S) (ht : d ≤ S) : Run L B S t (U++V) := by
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
    · have hh := ((hF.unwind i hj).book [] V).pad (b:=S) (by simpa) le_rfl
      simpa [R,hj.le,show i+1 ≤ width U from hj] using hh
    · rw [he i hj,he (i+1) (by omega),show i+1-width U=i-width U+1 by omega]
      exact (hG.unwind _ (by omega)).pad ht le_rfl

end Run

end Erdos749.Cedar
