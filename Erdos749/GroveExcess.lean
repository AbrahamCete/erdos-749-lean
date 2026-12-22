import Erdos749.GroveRate

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Grove
open Larch Fjord Trellis Harbor Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D H J K L M N R T W : ℕ}

/-! Remove *one* endpoint of each surplus ordered pair, choosing the
larger endpoint. Thus every prefix pays only for sums below twice its
length. A zero-density exceptional set of targets would not suffice. -/

variable {A B : Set ℕ}

def excess (A : Set ℕ) (C N : ℕ) := ∑ t ∈ range N, (sumRep A t - C)

theorem clean (A : Set ℕ) (C : ℕ) :
    ∃ B ⊆ A, (∀ t, sumRep B t ≤ C) ∧
      ∀ M, (box (A \ B) M).card ≤ excess A C (2*M) := by
  choose F hF hs using fun t =>
    exists_subset_card_eq (min_le_right C (fibers A t).card)
  let rest (t : ℕ) := fibers A t \ F t
  let top (p : Pair) := max p.1 p.2
  let bad := {x : ℕ | ∃ t, x ∈ (rest t).image top}
  let B := A \ bad
  refine ⟨B,Set.sdiff_subset,?_,?_⟩
  · intro t
    rw [sumRep_eq]
    refine le_trans (card_le_card ?_) ((hs t).le.trans (min_le_left ..))
    intro p hp
    obtain ⟨he,hx,hy⟩ := mem_fibers.mp hp
    by_contra hn
    have hh : top p ∈ bad := ⟨t,mem_image.mpr ⟨p,mem_sdiff.mpr
      ⟨mem_fibers.mpr ⟨he,hx.1,hy.1⟩,hn⟩,rfl⟩⟩
    unfold top at hh
    rcases le_total p.1 p.2 with hl | hl
    · exact hy.2 (by rwa [max_eq_right hl] at hh)
    exact hx.2 (by rwa [max_eq_left hl] at hh)
  intro M
  have he : box (A \ B) M ⊆ (range (2*M)).biUnion (fun t => (rest t).image top) := by
    intro x hx
    obtain ⟨hl,ha,hb⟩ := mem_box.mp hx
    have ht : x ∈ bad := by
      by_contra hn
      exact hb ⟨ha,hn⟩
    obtain ⟨t,ht⟩ := ht
    refine mem_biUnion.mpr ⟨t,mem_range.mpr ?_,ht⟩
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    have hsum := (mem_fibers.mp (mem_sdiff.mp hp).1).1
    unfold top at hl
    omega
  apply (card_le_card he).trans
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro t _
  apply card_image_le.trans
  unfold rest
  rw [card_sdiff_of_subset (hF t),hs,sumRep_eq]
  omega

lemma clean_size (h : ∀ t, sumRep B t ≤ C) (M : ℕ) :
    (box B M).card ^ 2 ≤ 2*M*C := by
  let F := box B M
  have hh : F ×ˢ F ⊆ (range (2*M)).biUnion (fibers B) := by
    intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨hl,hx⟩ := mem_box.mp hx
    obtain ⟨hr,hy⟩ := mem_box.mp hy
    exact mem_biUnion.mpr ⟨p.1+p.2,mem_range.mpr (by omega),mem_fibers.mpr ⟨rfl,hx,hy⟩⟩
  rw [sq,← card_product]
  apply (card_le_card hh).trans
  apply card_biUnion_le.trans
  simpa using sum_le_card_nsmul (range (2*M)) (fun t => (fibers B t).card) C
    (fun t _ => (sumRep_eq B t).ge.trans (h t))

lemma size_le (A B : Set ℕ) (M : ℕ) :
    (box A M).card ≤ (box (A \ B) M).card + (box B M).card := by
  refine le_trans (card_le_card ?_) (card_union_le ..)
  intro x hx
  obtain ⟨hl,ha⟩ := mem_box.mp hx
  by_cases hb : x ∈ B
  · exact mem_union_right _ (mem_box.mpr ⟨hl,hb⟩)
  exact mem_union_left _ (mem_box.mpr ⟨hl,ha,hb⟩)

theorem loss (A : Set ℕ) (C M : ℕ) :
    (box A M).card ≤ excess A C (2*M) + (2*M*C).sqrt := by
  obtain ⟨B,_,hc,hd⟩ := clean A C
  have he := clean_size hc M
  rw [sq] at he
  exact (size_le A B M).trans (Nat.add_le_add (hd M) (Nat.le_sqrt.mpr he))

/-- The deletion threshold at a finite horizon. -/
theorem spill (h : C+2*T < cost k N)
    (hd : ∀ M, T ≤ M → M ≤ N → 2*k*(box (A+A)ᶜ M).card ≤ M) :
    ∃ M, T ≤ M ∧ M ≤ N ∧ M < 2*k*(excess A C (2*M) * (box A M).card) := by
  obtain ⟨B,_,hc,hh⟩ := clean A C
  obtain ⟨M,hl,hr,he⟩ := edit h hd (B:=B) (fun t _ => hc t)
  exact ⟨M,hl,hr,he.trans_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hh M)))⟩

end Erdos749.Grove
