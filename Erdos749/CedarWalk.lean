import Erdos749.CedarCode

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {a b c d e f g h i j k l m n q r s t u v w x y z R H L N M : ℕ}

/-! Change one factorization at a time. Length and the maximum
number of live leaves are controlled independently. -/

variable {U V W : Bars} {B : ℕ}

/-- Repartition any bounded number of identical ground units, leaving
the exterior untouched. It is not necessary to display those units. -/
def Crack (L : ℕ) (U V : Bars) :=
  ∃ (Y Z X X' : Bars) (q : Rod), width X = width X' ∧ width X ≤ L ∧
    U = Y ++ scale X q ++ Z ∧ V = Y ++ scale X' q ++ Z

def Move (L : ℕ) (U V : Bars) := U = V ∨ Crack L U V

lemma Crack.width (h : Crack L U V) : Cedar.width U = Cedar.width V := by
  obtain ⟨Y,Z,X,X',q,hh,-,rfl,rfl⟩ := h
  simp [hh]

lemma Move.width (h : Move L U V) : Cedar.width U = Cedar.width V :=
  h.elim (congrArg _) Crack.width

lemma Move.symm (h : Move L U V) : Move L V U := by
  rcases h with rfl|⟨Y,Z,X,X',q,hh,hk,rfl,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨Y,Z,X',X,q,hh.symm,hh ▸ hk,rfl,rfl⟩

lemma Crack.book (h : Crack L U V) (A Z : Bars) :
    Crack L (A++U++Z) (A++V++Z) := by
  obtain ⟨P,Q,X,X',q,hh,hk,rfl,rfl⟩ := h
  exact ⟨A++P,Q++Z,X,X',q,hh,hk,by simp,by simp⟩

lemma Move.book (h : Move L U V) (A Z : Bars) :
    Move L (A++U++Z) (A++V++Z) :=
  h.imp (congrArg (fun M => A++M++Z)) (fun e => e.book A Z)

lemma Crack.turn (h : Crack L U V) : Crack L U.reverse V.reverse := by
  obtain ⟨P,Q,X,X',q,hh,hk,rfl,rfl⟩ := h
  exact ⟨Q.reverse,P.reverse,X.reverse,X'.reverse,q,by simpa,by simpa,by simp [scale],by simp [scale]⟩

lemma Move.turn (h : Move L U V) : Move L U.reverse V.reverse :=
  h.imp (congrArg List.reverse) Crack.turn

lemma scale_twice (U : Bars) (q r : Rod) :
    Cedar.scale (Cedar.scale U q) r = Cedar.scale U (q.join r) := by
  simp [Cedar.scale,List.map_map,Function.comp_def,Rod.join_assoc]

lemma Crack.scale (h : Crack L U V) (r : Rod) : Crack L (Cedar.scale U r) (Cedar.scale V r) := by
  obtain ⟨P,Q,X,X',q,hh,hk,rfl,rfl⟩ := h
  exact ⟨Cedar.scale P r,Cedar.scale Q r,X,X',q.join r,hh,hk,
    by simp [Cedar.scale,List.map_map,Function.comp_def,Rod.join_assoc],
    by simp [Cedar.scale,List.map_map,Function.comp_def,Rod.join_assoc]⟩

lemma Move.scale (h : Move L U V) (q : Rod) :
    Move L (Cedar.scale U q) (Cedar.scale V q) :=
  h.imp (congrArg (fun P => Cedar.scale P q)) (fun e => e.scale q)

lemma local_move (he : width U = width V) (hk : width U ≤ L) : Move L U V := by
  have hd (X : Bars) : scale X .dot = X := by simp [scale]
  exact .inr ⟨[],[],U,V,.dot,he,hk,by simp [hd],by simp [hd]⟩

structure Walk (L B t : ℕ) (U V : Bars) (P : ℕ → Bars) : Prop where
  start : P 0 = U
  stop : ∀ i ≥ t, P i = V
  many : ∀ i, (P i).length ≤ B
  move : ∀ i, Move L (P i) (P (i+1))

def Route (L B t : ℕ) (U V : Bars) := ∃ P, Walk L B t U V P

variable {P : ℕ → Bars}

lemma Walk.width (h : Walk L B t U V P) (i : ℕ) : Cedar.width (P i) = Cedar.width U := by
  induction i with
  | zero => rw [h.start]
  | succ i ih => exact (h.move i).width.symm.trans ih

namespace Route

lemma idle (h : U.length ≤ B) : Route L B t U U :=
  ⟨fun _ => U, rfl, fun _ _ => rfl, fun _ => h, fun _ => .inl rfl⟩

lemma single (h : Move L U V) (h1 : U.length ≤ B) (h2 : V.length ≤ B) :
    Route L B 1 U V := by
  refine ⟨fun i => if i = 0 then U else V, by simp, fun i hi => by simp [show i ≠ 0 by omega],
    fun i => by split <;> assumption,?_⟩
  intro i
  cases i with
  | zero => simpa
  | succ i => exact .inl rfl

lemma pad (h : Route L B t U V) (hb : B ≤ b) (ht : t ≤ s) : Route L b s U V := by
  obtain ⟨P,hP⟩ := h
  exact ⟨P,hP.start,fun i hi => hP.stop i (ht.trans hi),fun i => (hP.many i).trans hb,hP.move⟩

lemma book (h : Route L B t U V) (A Z : Bars) :
    Route L (A.length+B+Z.length) t (A++U++Z) (A++V++Z) := by
  obtain ⟨P,hP⟩ := h
  refine ⟨fun i => A++P i++Z,by rw [hP.start],fun i hi => by rw [hP.stop _ hi],
    fun i => ?_,fun i => (hP.move i).book A Z⟩
  simpa [add_assoc] using hP.many i

lemma turn (h : Route L B t U V) : Route L B t U.reverse V.reverse := by
  obtain ⟨P,hP⟩ := h
  exact ⟨fun i => (P i).reverse,by rw [hP.start],fun i hi => by rw [hP.stop _ hi],
    fun i => by simpa using hP.many i,fun i => (hP.move i).turn⟩

lemma back (h : Route L B t U V) : Route L B t V U := by
  obtain ⟨P,hP⟩ := h
  refine ⟨fun i => P (t-i), by simpa using hP.stop _ le_rfl,
    fun i hi => by rw [Nat.sub_eq_zero_of_le hi,hP.start],fun _ => hP.many _,?_⟩
  intro i
  rcases lt_or_ge i t with hi|hi
  · have hh := (hP.move (t-(i+1))).symm
    rw [show t-(i+1)+1 = t-i by omega] at hh
    exact hh
  · rw [Nat.sub_eq_zero_of_le hi,Nat.sub_eq_zero_of_le (by omega : t ≤ i+1)]
    exact .inl rfl

lemma chain (h : Route L B t U V) (g : Route L B s V W) : Route L B (t+s) U W := by
  obtain ⟨P,hP⟩ := h
  obtain ⟨Q,hQ⟩ := g
  let f i := if i ≤ t then P i else Q (i-t)
  have he (i) (hi : t ≤ i) : f i = Q (i-t) := by
    rcases hi.eq_or_lt with rfl|h'
    · simp [f,hP.stop _ le_rfl,hQ.start]
    · simp [f,h'.not_ge]
  refine ⟨f,by simp [f,hP.start],?_,?_,?_⟩
  · intro i hi
    rw [he i (by omega),hQ.stop _ (by omega)]
  · intro i; unfold f; split
    · exact hP.many _
    · exact hQ.many _
  · intro i
    rcases lt_or_ge i t with hi|hi
    · simpa [f, hi.le,show i+1 ≤ t from hi] using hP.move i
    · rw [he i hi,he (i+1) (by omega),show i+1-t=i-t+1 by omega]
      exact hQ.move _

end Route

end Erdos749.Cedar
