import Erdos749.GlacierTilt

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Glacier
open Width Packets Torrent

variable {a b c d e h i j k l m n p q r s t u v w x y z C D U V X Y K L M N R T W H : ℕ}
variable {A : Set ℕ} {F G S : Finset ℕ} {B δ η : ℝ}

variable {τ : ℝ}

def receipts (A : Set ℕ) (H N : ℕ) :=
  ∑ s ∈ Ico H N, (sumRep A s:ℝ) / den s

lemma paid (hc : GlobalCap A B) (ht : 0 ≤ τ) (hp : Price A τ) (hH : 1 ≤ H) (hl : L ≤ H) :
    2 * Erdos749.window (A+A) H (H*L) +
    101/100 * τ * (∑ s ∈ Ico H (H*L), penalty 2 (sumRep A s) / den s) ≤
      receipts A H (H*L) + diagonalFee B τ * √(2*B) := by
  refine le_trans ?_ (add_le_add_right
    (mul_le_mul_of_nonneg_left (diagonal_sum hc hH hl) (by unfold diagonalFee; positivity)) _)
  rw [Erdos749.window,receipts,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div,← add_div]
  exact div_le_div_of_nonneg_right (point_price hc ht hp _) (den_pos _).le

lemma actual (hc : GlobalCap A B) (hH : 1 ≤ H) (hL : 1 ≤ L) :
    receipts A H (H*L) ≤ hankel (box A (H*L)) (2*H) + B*(log 3+3) := by
  let w := fun s => 1 / den (2*H+s)
  have he : ∑ s ∈ Ico H (H*L), (sumRep A s:ℝ) * w s ≤ hankel (box A (H*L)) (2*H) := by
    rw [hankel,sum_reps (box_range _ _) w]
    have hs : Ico H (H*L) ⊆ range (2*(H*L)) :=
      fun s hs => mem_range.mpr (by have := mem_Ico.mp hs; omega)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun s _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (one_div_nonneg.mpr (den_pos _).le)))
    exact sum_le_sum fun s hs => le_of_eq (by rw [reps_eq _ (mem_Ico.mp hs).2])
  refine le_trans ?_ (add_le_add he (mul_le_mul_of_nonneg_left (shift_loss hH hL) hc.nn))
  rw [receipts,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  have hw : w s ≤ 1 / den s :=
    one_div_le_one_div_of_le (den_pos _) (by unfold den; gcongr; omega)
  rw [div_eq_mul_one_div]
  change _ ≤ (sumRep A s:ℝ) * w s + B * (1 / den s - w s)
  linarith only [mul_le_mul_of_nonneg_right (hc s) (sub_nonneg.mpr hw)]

def slope (δ τ : ℝ) := 2*δ + 8*τ*(δ-747/1000)

/-- An absolute error bound for each δ, B, τ, independent of both endpoints
and of the particular set. -/
theorem tilted (hd : 0 ≤ δ) (B : ℝ) (ht : 0 ≤ τ) :
    ∃ M : ℝ, ∀ {A : Set ℕ}, GlobalCap A B → Price A τ →
      ∀ {H L : ℕ}, 1 ≤ L → L ≤ H → Coverage δ A H (H*L) →
        slope δ τ * log (L:ℝ) - M ≤ hankel (box A (H*L)) (2*H) := by
  obtain ⟨D,hD,hh⟩ := Angular.reward_window Angular.Five.limited Angular.five_price
  refine ⟨(2+8*τ)*(δ*(log 3+2)+1) + D*τ*(1+2*B) +
    B*(log 3+3) + diagonalFee B τ * √(2*B),?_⟩
  intro A hc hp H L hL hl hh'
  have hH := hL.trans hl
  have ha := (five_window_pay A H (H*L)).trans (hh A (Nat.le_mul_of_pos_right H hL))
  push_cast at ha
  have hb := mul_le_mul_of_nonneg_left (add_le_add_right (Angular.endpoint_bound hc H) 1) hD
  have hw := width_upper H hL
  have hr := paid hc ht hp hH hl
  have hu := actual hc hH hL
  unfold slope
  linarith only [mul_le_mul_of_nonneg_left ha ht,mul_le_mul_of_nonneg_left hb ht,
    mul_le_mul_of_nonneg_left hw ht,hr,hu,
    mul_le_mul_of_nonneg_left (credit hd hh' hH hL) (by positivity : 0 ≤ 2+8*τ)]

end Erdos749.Glacier
