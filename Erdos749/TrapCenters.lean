import Erdos749.TrapWordCap

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

/-!
Below four the obstruction changes kind. A pair of different
companion points can lie over at most two common target sums.
-/

def matchesAt (D : Set ℕ) (n a : ℕ) := a ≤ n ∧ n-a ∈ D

def bridge (D : Set ℕ) (a b n : ℕ) := a < b ∧ matchesAt D n a ∧ matchesAt D n b

lemma three_cap (hd : ∀ n, sumRep D n ≤ 3) : compatible D D 3 := by
  intro n
  rw [self]
  exact hd n

lemma rigid (hd : ∀ n, sumRep D n ≤ 3) (hu : bridge D a b u)
    (hv : bridge D a b v) (hl : u < v) : v = u + (b-a) := by
  obtain ⟨hab,⟨ha,h₁⟩,hb,h₂⟩ := hu
  obtain ⟨_,⟨hc,h₃⟩,he,h₄⟩ := hv
  let T : Finset ℕ := {u-a,u-b,v-a,v-b}
  have hh : T.card ≤ 3 := by
    refine (three_cap hd).test (n := u-a+(v-b)) ?_ ?_
    · intro x hx
      simp only [T,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> assumption
    · intro x hx
      simp only [T,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl
      · rw [show u-a+(v-b)-(u-a)=v-b by omega]
        exact ⟨by omega,h₄⟩
      · rw [show u-a+(v-b)-(u-b)=v-a by omega]
        exact ⟨by omega,h₃⟩
      · rw [show u-a+(v-b)-(v-a)=u-b by omega]
        exact ⟨by omega,h₂⟩
      · rw [show u-a+(v-b)-(v-b)=u-a by omega]
        exact ⟨by omega,h₁⟩
  by_contra hn
  unfold T at hh
  rw [card_insert_of_notMem (by simp; omega),card_insert_of_notMem (by simp; omega),
    card_insert_of_notMem (by simp; omega),card_singleton] at hh
  omega

def centers (D : Set ℕ) (a b : ℕ) : Finset ℕ :=
  if h : ∃ n, bridge D a b n then {Nat.find h,Nat.find h+(b-a)} else ∅

lemma centers_card (D : Set ℕ) (a b : ℕ) : (centers D a b).card ≤ 2 := by
  unfold centers
  split
  · exact card_le_two
  · simp

lemma centers_mem (hd : ∀ n, sumRep D n ≤ 3) (h : bridge D a b n) :
    n ∈ centers D a b := by
  have hh : ∃ m, bridge D a b m := ⟨_,h⟩
  unfold centers
  rw [dite_eq_left hh]
  rcases (Nat.find_min' hh h).eq_or_lt with he|hl
  · exact mem_insert.mpr (Or.inl he.symm)
  · exact mem_insert_of_mem (mem_singleton.mpr (rigid hd (Nat.find_spec hh) h hl))

end Erdos749.Trap
