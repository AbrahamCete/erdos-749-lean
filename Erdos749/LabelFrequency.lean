import Erdos749.LabelBlock

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Label

/-!
Uniform finite theorem: for every b, at most N/b plus a constant
many levels in any window of length N can have square-root density bounded below.
The constant is independent of the ambient sets, labels, and maps.
-/

variable {α β : Type} {I : Finset α} {f : α → ℕ → β}
  {A F U X : Finset ℕ} {g i j r d s N b t : ℕ}

def length (s g b r : ℕ) := 2*b*quota s g r+1

def error (g : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, s, b => b*(s+1)
  | r+1, s, b =>
    let T := length s g b (r+1)
    b*s + T + error g r (depth s (r+1) T) (2*b*(r+1))

def exceptional (A : Finset ℕ) (I : Finset α) (f : α → ℕ → β) (s t a N : ℕ) :=
  (levels A s a N).filter fun i => s ≤ i ∧ quiet A I f t i

lemma levels_split (A : Finset ℕ) (I : Finset α) (f : α → ℕ → β) (s t a N : ℕ) :
    (levels A s a N).card ≤ s+(exceptional A I f s t a N).card+
      ∑ c ∈ I, (levels (shadow A (I.erase c) f) t a N).card := by
  let X := exceptional A I f s t a N
  let Y (c : α) := levels (shadow A (I.erase c) f) t a N
  have hh : levels A s a N ⊆ (range s ∪ X) ∪ I.biUnion Y := by
    intro i hi
    by_cases h : s ≤ i
    · by_cases hq : quiet A I f t i
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,h,hq⟩))
      · unfold quiet at hq
        push Not at hq
        obtain ⟨c,hc,he⟩ := hq
        exact mem_union_right _ (mem_biUnion.mpr
          ⟨c,hc,mem_filter.mpr ⟨(mem_filter.mp hi).1,he⟩⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_range.mpr (not_le.mp h)))
  refine (card_le_card hh).trans ((card_union_le _ _).trans
    (Nat.add_le_add (by simpa only [card_range] using card_union_le (range s) X)
      card_biUnion_le))

lemma Model.exception (h : Model A I f g) (s b a N : ℕ) :
    let T := length s g b I.card
    2*b*(exceptional A I f s (depth s I.card T) a N).card ≤ N+T := by
  intro T
  apply h.count_quiet
  · exact (filter_subset _ _).trans (filter_subset _ _)
  · intro i hi
    obtain ⟨hl,hu,hq⟩ := mem_filter.mp hi
    exact ⟨hu,(mem_filter.mp hl).2,hq⟩
  · exact Nat.le_succ _
  · exact Nat.succ_pos _

lemma Model.empty (h : Model A I f g) (hi : I.card = 0) (s a N : ℕ) :
    (levels A s a N).card ≤ s+1 := by
  have hh : A.card ≤ 1 := card_le_one.mpr (by
    intro x hx y hy
    refine h.sep x hx y hy ?_
    simp [card_eq_zero.mp hi])
  refine (card_le_card ?_).trans_eq (card_range _)
  intro i he
  have hx : 4^i ≤ 4^s * (front A i).card := (mem_filter.mp he).2
  have hu := (card_le_card (inter_subset_left (s₁ := A) (s₂ := range (16^i)))).trans hh
  have hv : (4:ℕ)^i ≤ 4^s := hx.trans ((Nat.mul_le_mul_left _ hu).trans_eq (mul_one _))
  apply mem_range.mpr
  by_contra! h'
  exact hv.not_gt (Nat.pow_lt_pow_right (by decide) h')

/-- The factor 1/b in the bound is arbitrary. No cap on actual
difference multiplicities or even on the self-sum count is assumed. -/
theorem frequency (g r s b a N : ℕ) (hi : I.card = r) (h : Model A I f g) :
    b*(levels A s a N).card ≤ N + error g r s b := by
  induction r generalizing A I s b with
  | zero =>
    exact (Nat.mul_le_mul_left _ (h.empty hi s a N)).trans (Nat.le_add_left _ _)
  | succ r ih =>
    let T := length s g b (r+1)
    let t := depth s (r+1) T
    let B := 2*b*(r+1)
    let e := error g r t B
    have hu : B*(∑ c ∈ I, (levels (shadow A (I.erase c) f) t a N).card) ≤
        (r+1)*(N+e) := by
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ _c ∈ I, (N+e) := by
          refine sum_le_sum fun c hc => ih t B ?_ (h.reduced (erase_subset c I))
          rw [card_erase_of_mem hc,hi,Nat.add_sub_cancel]
        _ = _ := by rw [sum_const,smul_eq_mul,hi]
    have hv : 2*b*(∑ c ∈ I, (levels (shadow A (I.erase c) f) t a N).card) ≤ N+e := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos r)
      exact le_trans (le_of_eq (by dsimp [B]; ring)) hu
    have hx := h.exception s b a N
    dsimp only at hx
    rw [hi] at hx
    change 2*b*(exceptional A I f s t a N).card ≤ N+T at hx
    have hs := Nat.mul_le_mul_left (2*b) (levels_split A I f s t a N)
    change b*(levels A s a N).card ≤ N+(b*s+T+e)
    linarith only [hv,hx,hs,Nat.zero_le T,Nat.zero_le e]

end Erdos749.Label
