import Erdos749.CedarReturn

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {a b c d e f g h i j k l m n q r s t u v w x y z R H L N M : ℕ}

/-! Given two smooth decompositions of the *same* interval,
sweep a unit seam. Neither end ever has all its units open. -/

variable {U V : Bars} {B : ℕ}

lemma weave {F G : ℕ → Bars} (hF : Reel L a t U F) (hG : Reel L b t V G)
    (hu : width U = n) (hv : width V = n) :
    Route L (b+a) (n*(2*t)) U V.reverse := by
  let Z (j : ℕ) := (G (n-j)).reverse ++ F j
  have hh (i : ℕ) (hi : i < n) :
      Route L (b+a) (2*t) (Z i) (Z (i+1)) := by
    have hu' := ((hF.unwind i (by omega)).book (G (n-i)).reverse []).pad
      (b:=b+a) (by simp; exact hG.many _) le_rfl
    have hv' := ((hG.unwind (n-(i+1)) (by omega)).back.turn.book [] (F (i+1))).pad
      (b:=b+a) (by simp; exact hF.many _) le_rfl
    rw [two_mul]
    unfold Z
    simp only [List.append_nil] at hu'
    simp only [List.reverse_cons,List.nil_append,List.append_assoc,List.singleton_append,
      show n-(i+1)+1 = n-i by omega] at hv'
    exact hu'.chain hv'
  have he (j) (hj : j ≤ n) : Route L (b+a) (j*(2*t)) (Z 0) (Z j) := by
    induction j with
    | zero =>
      apply Route.idle
      simpa [Z] using Nat.add_le_add (hG.many n) (hF.many 0)
    | succ j ih =>
      rw [add_mul,one_mul]
      exact (ih (by omega)).chain (hh j hj)
  have he' := he n le_rfl
  have hf := hF.stop
  have hg := hG.stop
  rw [hu] at hf
  rw [hv] at hg
  simpa [Z,hG.start,hF.start,hf,hg] using he'

theorem zipper (hU : Spells L a n U) (hV : Spells L b n V) (hn : n ≤ 2^h) :
    Route L (b+a+2*L*h) (2*h*2^h) U V := by
  have hVr : Spells L b n V.reverse :=
    ⟨by simpa using hV.size,by simpa using hV.many,fun _ hp => hV.good _ (List.mem_reverse.mp hp)⟩
  obtain ⟨F,hF⟩ := Spool.bundle hU hn
  obtain ⟨G,hG⟩ := Spool.bundle hVr hn
  have hw := weave hF hG hU.size hVr.size
  rw [List.reverse_reverse,List.length_reverse] at hw
  exact hw.pad (by have := hU.many; have := hV.many; nlinarith)
    (by rw [mul_comm n]; exact Nat.mul_le_mul_left _ hn)

namespace Code

def prior (C : Code L h B) (k : ℕ) := C.pay (k-1) ++ [Rod.dot]

lemma begin (C : Code L h B) (hk : 0 < k) (hk' : k ≤ 2^h) :
    Spells L (B+1) k (C.prior k) := by
  have hu := C.spell (k-1) (by omega)
  refine ⟨by simp [prior,hu.size,Rod.size]; omega,by simpa [prior] using hu.many,?_⟩
  intro p hp
  rcases List.mem_append.mp hp with he | he
  · exact hu.good _ he
  · rw [List.mem_singleton.mp he]; trivial

def allowance (L h B : ℕ) :=
  min (B+(B+1)+2*L*h) ((Nat.log 2 h+2)*(8*B+4))

theorem direct (C : Code L h B) (hk : 0 < k) (hk' : k ≤ 2^h) :
    Route L (allowance L h B) ((2^h)^12) (C.prior k) (C.pay k) := by
  unfold allowance
  rcases le_total (B+(B+1)+2*L*h) ((Nat.log 2 h+2)*(8*B+4)) with he|he
  · rw [min_eq_left he]
    apply (zipper (C.begin hk hk') (C.spell _ hk') hk').pad le_rfl
    by_cases hz : h = 0
    · simp [hz]
    have hn : h ≤ 2^h := (Nat.lt_two_pow_self (n:=h)).le
    have hu : 2 ≤ 2^h := Nat.le_self_pow hz _
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul hu hn)).trans
      (by rw [← sq,← pow_succ]; exact Nat.pow_le_pow_right (by positivity) (by decide))
  rw [min_eq_right he]
  have hx : h ≠ 0 := by
    rintro rfl; simp at he; omega
  have hl : 2 ≤ L := by
    have hb := (C.spell _ le_rfl).good (Rod.binary h) (by simp [C.full])
    cases h with
    | zero => contradiction
    | succ h => exact hb.1
  have hn : h < 2^(Nat.log 2 h+1) := Nat.lt_pow_succ_log_self (by decide) _
  apply (switching C hl (Nat.log 2 h+1) (C.begin hk hk') ((C.spell _ hk').pad (Nat.le_succ _)) hk'
    (hk'.trans (Nat.pow_le_pow_right (by decide) hn.le))).pad le_rfl
  rw [pow_succ 2,← pow_mul]
  have hh := Nat.pow_log_le_self 2 hx
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Choose the least positive space for the common time allowance.
A better switching algorithm can be plugged in without changing
the rest of the clock or its probabilistic guard. -/
def Feasible (L h B s : ℕ) :=
  0 < s ∧ ∀ (C : Code L h B) (k : ℕ), 0 < k → k ≤ 2^h →
    Route L s ((2^h)^12) (C.prior k) (C.pay k)

lemma admissible (L h B : ℕ) : Feasible L h B (allowance L h B) := by
  refine ⟨?_,fun C _ hk hk' => C.direct hk hk'⟩
  unfold allowance
  positivity

lemma available (L h B : ℕ) : ∃ s, Feasible L h B s := ⟨_,admissible L h B⟩

def space (L h B : ℕ) := Nat.find (available L h B)

lemma space_pos (L h B : ℕ) : 0 < space L h B :=
  (Nat.find_spec (available L h B)).1

lemma space_le (L h B : ℕ) : space L h B ≤ allowance L h B :=
  Nat.find_min' (available L h B) (admissible L h B)

lemma space_bound (hp : 0 < s) (hs : Switch L B h (2^h) s ((2^h)^12)) :
    space L h B ≤ s := by
  apply Nat.find_min' (available L h B)
  exact ⟨hp,fun C _ hk hk' =>
    hs (C.begin hk hk') ((C.spell _ hk').pad (Nat.le_succ _)) hk' hk'⟩

theorem path (C : Code L h B) (hk : 0 < k) (hk' : k ≤ 2^h) :
    Route L (space L h B) ((2^h)^12) (C.prior k) (C.pay k) :=
  (Nat.find_spec (available L h B)).2 C k hk hk'

def stage (C : Code L h B) (k : ℕ) : ℕ → Bars :=
  if e : 0 < k ∧ k ≤ 2^h then (C.path e.1 e.2).choose else fun _ => []

lemma stages (C : Code L h B) (hk : 0 < k) (hk' : k ≤ 2^h) :
    Walk L (space L h B) ((2^h)^12) (C.prior k) (C.pay k) (C.stage k) := by
  unfold stage; rw [dite_eq_left (And.intro hk hk')]
  exact (C.path hk hk').choose_spec

lemma weight (C : Code L h B) (hk : 0 < k) (hk' : k ≤ 2^h) (i : ℕ) :
    width (C.stage k i) = k :=
  ((C.stages hk hk').width _).trans (C.begin hk hk').size

lemma singleton (C : Code L h B) : C.pay 1 = [.dot] := by
  have hh := (C.spell 1 Nat.one_le_two_pow).size
  cases hP : C.pay 1 with
  | nil => simp [hP] at hh
  | cons p U =>
    rw [hP,width_cons] at hh
    cases p with
    | dot =>
      cases U with
      | nil => rfl
      | cons q U => rw [Rod.size,width_cons] at hh; have := q.pos; omega
    | node k hk p =>
      have he := Nat.le_mul_of_pos_right k p.pos
      rw [Rod.size] at hh; omega

end Code

end Erdos749.Cedar
