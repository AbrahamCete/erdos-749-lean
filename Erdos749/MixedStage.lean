import Erdos749.MixedUpper

open Finset Real Erdos749.Packets Erdos749.Janson
open scoped Classical
noncomputable section
namespace Erdos749.Mixed

/-!
A stage fills the tested interval by its own sums, up to 23/K² of
the length. The history and its response will meet the *same* cap.
-/

variable {P p s k A B L N H C K : ℕ} {D F S : Finset ℕ}

def allowance (K : ℕ) := 81920 * volume K

def stage (N K C : ℕ) (D : Finset ℕ) :=
  D ⊆ range N ∧ K^2*(holes D N).card ≤ 23*N ∧ ∀ n, ways D D n ≤ C

lemma stage.card_sq (h : stage N K C D) : D.card^2 ≤ 2*N*C := by
  have he : D.card^2 = ∑ n ∈ range (2*N), ways D D n := by
    have hh : Set.MapsTo Erdos749.total (pairs D) (range (2*N)) := pair_range h.1
    simpa [pairs,sq,ways,solutions] using card_eq_sum_card_fiberwise hh
  rw [he]
  refine (sum_le_sum (fun n _ => h.2.2 n)).trans ?_
  rw [sum_const,card_range,smul_eq_mul]

lemma size_from_holes (D : Finset ℕ) (N : ℕ) :
    N ≤ (holes D N).card + D.card^2 := by
  have hh : range N ⊆ holes D N ∪ support D := by
    intro n hn
    by_cases h : n ∈ support D
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hn,h⟩)
  have hc : (support D).card ≤ D.card^2 := by
    refine card_image_le.trans ?_
    rw [pairs,card_product,sq]
  exact (card_range N).symm.le.trans <| (card_le_card hh).trans <|
    (card_union_le _ _).trans (Nat.add_le_add_left hc _)

lemma stage.card_large (h : stage (P^2) K C D) (hK : 8 ≤ K) : P ≤ 2*D.card := by
  have hh : 46*(holes D (P^2)).card ≤ 23*P^2 :=
    (Nat.mul_le_mul_right _ (by nlinarith : 46 ≤ K^2)).trans h.2.1
  have := size_from_holes D (P^2)
  nlinarith

lemma stage.card_cost (h : stage (P^2) K (A*k) D) :
    D.card^2 ≤ 2*A*k*P^2 := h.card_sq.trans_eq (by ring)

lemma stage.enlarge (h : stage N K C S) (hd : D ⊆ range N) (hr : ∀ n, ways D D n ≤ B)
    (hm : ∀ n, ways D S n ≤ H) :
    stage N K (B + 2*H + C) (D ∪ S) := by
  refine ⟨union_subset hd h.1, (Nat.mul_le_mul_left _
    (holes_mono (subset_union_right (s₁ := D) (s₂ := S)) _)).trans h.2.1,?_⟩
  intro n
  apply (ways_union_left _ _ _ _).trans
  apply (Nat.add_le_add (ways_union _ _ _ _) (ways_union _ _ _ _)).trans
  rw [ways_comm S D]
  linarith only [hr n,hm n,h.2.2 n]

lemma stage.relax (h : stage N K C D) (hc : C ≤ B) :
    stage N K B D := ⟨h.1,h.2.1,fun n => (h.2.2 n).trans hc⟩

end Erdos749.Mixed
