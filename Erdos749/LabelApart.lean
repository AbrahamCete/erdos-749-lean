import Erdos749.LabelBucket

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Label

/-!
If no shadow is appreciable, discard all pairs agreeing in at least
one coordinate. The remaining pairs have a fixed per-gap budget.
-/

variable {α β : Type} {I : Finset α} {f : α → ℕ → β}
  {A F U X : Finset ℕ} {g i j r d s N b t : ℕ}

def quiet (A : Finset ℕ) (I : Finset α) (f : α → ℕ → β) (t i : ℕ) :=
  ∀ c ∈ I, ¬ hot (shadow A (I.erase c) f) t i

def edges (F : Finset ℕ) (d : ℕ) (I : Finset α) (f : α → ℕ → β) :=
  (bins F d).filter (apart I f)

def alignedSet (F : Finset ℕ) (I : Finset α) (f : α → ℕ → β) :=
  I.biUnion fun c => (pairs F).filter fun p => f c p.1 = f c p.2

lemma split_pairs (F : Finset ℕ) (I : Finset α) (f : α → ℕ → β) (d : ℕ) :
    (bins F d).card ≤ (edges F d I f).card + (alignedSet F I f).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro p hp
  by_cases h : apart I f p
  · exact mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)
  · unfold apart at h
    push Not at h
    obtain ⟨c,hc,he⟩ := h
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨c,hc,mem_filter.mpr ⟨(mem_filter.mp hp).1,he⟩⟩)

lemma Model.few (h : Model A I f g) (hq : quiet A I f t i) :
    4^t*(alignedSet (fresh A s i) I f).card ≤ I.card*16^i := by
  let F := fresh A s i
  refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _c ∈ I, 16^i := by
      refine sum_le_sum ?_
      intro c hc
      let S := front (shadow A (I.erase c) f) i
      have hh : 4^t*S.card ≤ 4^i := le_of_not_ge (hq c hc)
      refine (Nat.mul_le_mul_left _ (h.aligned c (fresh_sub _ _ _))).trans ?_
      calc
        _ = F.card * (4^t*S.card) := by dsimp [F,S]; ring
        _ ≤ 4^i * 4^i := Nat.mul_le_mul (fresh_size _ _ _) hh
        _ = 16^i := (sq _).symm.trans (square_base i)
    _ = _ := by rw [sum_const,smul_eq_mul]

lemma Model.many (h : Model A I f g) (hx : hot A s i) (hs : s ≤ i)
    (hj : j ≤ i) (ht : 8*16^s*I.card*16^i ≤ 4^t*16^j)
    (hq : quiet A I f t i) : 16^j ≤ 8*16^s*(edges (fresh A s i) (16^j) I f).card := by
  let F := fresh A s i
  have hh : 8*16^s*(alignedSet F I f).card ≤ 16^j := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (4:ℕ)^t)
    calc
      _ = 8*16^s*(4^t*(alignedSet F I f).card) := by ring
      _ ≤ 8*16^s*(I.card*16^i) := Nat.mul_le_mul_left _ (h.few hq)
      _ ≤ _ := by rw [← mul_assoc]; exact ht
  have hu := (bins_level hx hs hj).trans (Nat.mul_le_mul_left _ (split_pairs F I f (16^j)))
  change 16^j ≤ 8*16^s*(edges F (16^j) I f).card
  linarith only [hu,hh]

end Erdos749.Label
