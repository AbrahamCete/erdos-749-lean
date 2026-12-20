import Erdos749.CubeBottom

open Finset Real AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Joint

/-! The missing-target charge can be made exponentially small without
requiring an additional block of d+1 forced pairs for every bit. Reverse
the insertion cube and use only vertices far from the empty corner. -/

variable {U B T F : Finset ℕ} {d n s : ℕ} {f : Finset ℕ → ℝ}

lemma complement (g : Finset ℕ → ℝ) (B : Finset ℕ) :
    ∑ U ∈ B.powerset, g (B \ U) = ∑ W ∈ B.powerset, g W := by
  refine sum_bij' (fun U _ => B \ U) (fun W _ => B \ W)
    (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
    ?_ ?_ (fun _ _ => rfl)
  all_goals
    intro W hW
    have := mem_powerset.mp hW
    ext x; simp only [mem_sdiff]; grind

lemma ends_union (n : ℕ) (U V : Finset ℕ) :
    ends n (U ∪ V) = ends n U ∪ ends n V := by
  unfold ends
  rw [image_union]
  ac_rfl

lemma reverse_cube (h : Cube n d f) (F : Finset ℕ) (hb : B ⊆ slots n)
    (ht : T ⊆ B) (hd : d < T.card) :
    alt (fun W => f (F ∪ ends n (B \ W))) T = 0 := by
  have he := h (F ∪ ends n (B \ T)) T (ht.trans hb) hd
  rw [← complement (fun U => (-1:ℝ)^U.card * f ((F ∪ ends n (B \ T)) ∪ ends n U)) T] at he
  rw [← mul_zero ((-1:ℝ)^T.card),← he,Finset.mul_sum]
  refine sum_congr rfl fun W hW => ?_
  have hw := mem_powerset.mp hW
  have he : B \ W = (B \ T) ∪ (T \ W) := by
    ext x; simp only [mem_sdiff,mem_union]; grind
  have hs : (-1:ℝ)^T.card * (-1:ℝ)^(T \ W).card = (-1:ℝ)^W.card := by
    rw [← pow_add,show T.card+(T \ W).card = W.card+2*(T \ W).card by
      rw [card_sdiff_of_subset hw]; have := card_le_card hw; omega,
      pow_add,pow_mul]
    norm_num
  dsimp only
  rw [← mul_assoc,hs,he,ends_union,union_assoc]

lemma distant (h : Cube n d f) (F : Finset ℕ) (hb : B ⊆ slots n)
    (hs : d+s ≤ B.card) :
    |f F| ≤ ∑ U ∈ B.powerset, if s ≤ U.card then 2^U.card * |f (F ∪ ends n U)| else 0 := by
  have he := interpolate (B := B) (f := fun W => f (F ∪ ends n (B \ W)))
    (d := d) (fun _ => reverse_cube h F hb)
  simp only [show B \ B = ∅ by simp,show ends n ∅ = ∅ by simp [ends],union_empty] at he
  apply he.trans
  rw [← complement (fun U => if s ≤ U.card then 2^U.card * |f (F ∪ ends n U)| else 0) B]
  apply sum_le_sum
  intro W hW
  have hw := mem_powerset.mp hW
  rw [card_sdiff_of_subset hw]
  split_ifs <;> first | exact le_rfl | positivity | omega

end Erdos749.Moment.Joint
