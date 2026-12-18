import Erdos749.PartnerAverage

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Partner

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {g p l t z y x L K : ℕ} {I : Finset ℕ} {P : Finset Pair}

/-! The unordered representation count, including a possible
diagonal, is the ceiling of half the ordered count. A new point
affects a fixed sum by at most one unordered representation. -/

def count (F : Finset ℕ) (n : ℕ) := (ways F F n + 1)/2

def touches (F : Finset ℕ) (x n : ℕ) := n=x+x ∨ ∃ e ∈ F, n=x+e

lemma touches_count (I F : Finset ℕ) (n : ℕ) :
    (I.filter (fun x => touches F x n)).card ≤ F.card+1 := by
  refine le_trans (b := (insert (n/2) (F.image (fun e => n-e))).card) (card_le_card ?_) ?_
  · intro x hx
    rcases (mem_filter.mp hx).2 with h|⟨e,he,h⟩
    · exact mem_insert.mpr (Or.inl (by omega))
    · exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨e,he,by omega⟩))
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)

lemma one_more (F : Finset ℕ) (x n : ℕ) : count (insert x F) n ≤ count F n + 1 := by
  let T : Finset Pair := {(x,n-x),(n-x,x)}
  have hs : solutions (insert x F) (insert x F) n ⊆ solutions F F n ∪ T := by
    intro v hv
    obtain ⟨⟨ha,hb⟩,he⟩ := mem_solutions.mp hv
    rcases mem_insert.mp ha with h|ha
    · exact mem_union_right _ (mem_insert.mpr (Or.inl (Prod.ext h (by dsimp; omega))))
    rcases mem_insert.mp hb with h|hb
    · exact mem_union_right _ (mem_insert.mpr (Or.inr
        (mem_singleton.mpr (Prod.ext (by dsimp; omega) h))))
    exact mem_union_left _ (mem_solutions.mpr ⟨⟨ha,hb⟩,he⟩)
  have he := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (show T.card ≤ 2 from card_le_two) _))
  unfold count ways
  omega

lemma no_more (h : ¬ touches F x n) : count (insert x F) n ≤ count F n := by
  have hs : solutions (insert x F) (insert x F) n ⊆ solutions F F n := by
    intro v hv
    obtain ⟨⟨ha,hb⟩,he⟩ := mem_solutions.mp hv
    rcases mem_insert.mp ha with hx|ha <;> rcases mem_insert.mp hb with hy|hb
    · exact (h (Or.inl (by omega))).elim
    · exact (h (Or.inr ⟨_,hb,by omega⟩)).elim
    · exact (h (Or.inr ⟨_,ha,by omega⟩)).elim
    exact mem_solutions.mpr ⟨⟨ha,hb⟩,he⟩
  have := card_le_card hs
  unfold count ways
  omega

def power (F : Finset ℕ) (y n : ℕ) := (1+y)^count F n

def tax (F : Finset ℕ) (y x n : ℕ) := if touches F x n then power F y n else 0

lemma power_step (F : Finset ℕ) (x y n : ℕ) :
    power (insert x F) y n ≤ power F y n + y*tax F y x n := by
  unfold tax power
  split
  · have hh := Nat.pow_le_pow_right (show 0 < 1+y by omega) (one_more F x n)
    rw [pow_succ] at hh
    nlinarith only [hh]
  next h =>
    simpa using Nat.pow_le_pow_right (show 0 < 1+y by omega) (no_more h)

end Erdos749.Trap.Partner
