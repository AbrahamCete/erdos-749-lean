import Erdos749.ExposureSlices

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Exposure

/-! A signed density depending only on the intersection size and
annihilating the first k factorial moments also annihilates each
inclusion query involving at most k points on one side. -/

variable {S A F : Bits} {r j k : ℕ}

lemma fall_succ (j n : ℕ) : fall (j+1) n = ((n:ℝ)-j)*fall j n := by
  linarith only [fall_sub j n,fall_step j n]

lemma fall_mix (y r i j : ℕ) (h : y ≤ r) :
    fall i y * fall (j+1) (r-y) =
      ((r:ℝ)-j-i)*(fall i y * fall j (r-y)) - fall (i+1) y * fall j (r-y) := by
  rw [fall_succ j,fall_succ i,Nat.cast_sub h]
  ring

lemma mixed_zero (f : ℕ → ℝ)
    (he : ∀ i ≤ k, ∑ G ∈ powersetCard r S, f (F ∩ G).card * fall i (F ∩ G).card = 0)
    (i j) (h : i+j ≤ k) :
    (∑ G ∈ powersetCard r S, f (F ∩ G).card *
      (fall i (F ∩ G).card * fall j (r-(F ∩ G).card))) = 0 := by
  induction j generalizing i with
  | zero =>
    simp only [show ∀ x, fall 0 x = 1 by simp [fall],mul_one]
    exact he i h
  | succ j ih =>
    calc
      _ = ((r:ℝ)-j-i) * (∑ G ∈ powersetCard r S, f (F ∩ G).card *
          (fall i (F ∩ G).card * fall j (r-(F ∩ G).card))) -
          ∑ G ∈ powersetCard r S, f (F ∩ G).card *
            (fall (i+1) (F ∩ G).card * fall j (r-(F ∩ G).card)) := by
        rw [Finset.mul_sum,← sum_sub_distrib]
        refine sum_congr rfl fun G hg => ?_
        have hx := (card_le_card (inter_subset_right (s₁ := F) (s₂ := G))).trans_eq
          (mem_powersetCard.mp hg).2
        rw [fall_mix _ _ _ _ hx]
        ring
      _ = 0 := by rw [ih _ (by omega),ih _ (by omega)]; ring

lemma split_sum (F S : Bits) (r) (g : Bits → ℝ) :
    ∑ G ∈ powersetCard r S, g G = ∑ j ∈ range (r+1), ∑ G ∈ slice S F r j, g G := by
  symm
  refine sum_fiberwise_of_maps_to (g := fun G => (F ∩ G).card) ?_ g
  intro G hg
  exact mem_range.mpr (Nat.lt_succ_of_le ((card_le_card inter_subset_right).trans_eq
    (mem_powersetCard.mp hg).2))

lemma via_slice (hf : F ⊆ S) (r : ℕ) (f : ℕ → ℝ) :
    ∑ G ∈ powersetCard r S, f (F ∩ G).card =
      ∑ j ∈ range (r+1), ways S.card F.card r j * f j := by
  rw [split_sum F]
  refine sum_congr rfl fun j hj => ?_
  rw [← slice_card hf (Nat.le_of_lt_succ (mem_range.mp hj)),← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun _ hg => by rw [(mem_filter.mp hg).2]

lemma cancel_query (hf : F ⊆ S) (ha : A ⊆ S) (f : ℕ → ℝ)
    (he : ∀ i ≤ k, ∑ G ∈ powersetCard r S, f (F ∩ G).card * fall i (F ∩ G).card = 0)
    (hc : A.card ≤ k) :
    (∑ G ∈ powersetCard r S, f (F ∩ G).card * query A G) = 0 := by
  let i := (F ∩ A).card
  let j := (A \ F).card
  have hh : i+j ≤ k := by
    unfold i j
    rw [inter_comm,card_inter_add_card_sdiff]
    exact hc
  have hm := mixed_zero f he i j hh
  rw [via_slice hf r (fun y => f y * (fall i y * fall j (r-y)))] at hm
  let D := fall i F.card * fall j (S.card-F.card)
  rw [split_sum F]
  calc
    _ = (∑ y ∈ range (r+1), ways S.card F.card r y * (f y * (fall i y * fall j (r-y)))) / D := by
      rw [Finset.sum_div]
      refine sum_congr rfl fun y hy => ?_
      calc
        _ = f y * ∑ G ∈ slice S F r y, query A G := by
          rw [Finset.mul_sum]
          exact sum_congr rfl fun _ h => by rw [(mem_filter.mp h).2]
        _ = _ := by
          rw [slice_query hf (Nat.le_of_lt_succ (mem_range.mp hy)) ha]
          unfold share D i j
          ring
    _ = _ := by rw [hm,zero_div]

end Erdos749.Moment.Exposure
