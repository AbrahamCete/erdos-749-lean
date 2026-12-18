import Erdos749.WindowLoss

open Finset MeasureTheory Real Filter
open scoped Classical
noncomputable section
namespace Erdos749.Angular

/-!
Use ordinary averaging on product squares and the strengthened
diagonal inequality on crossed squares. Different rows may have
different signs; only the squared fiber sums are nonnegative.
-/

theorem smoothed_product (F : Finset ℕ) {L H : ℕ} (hL : 1 ≤ L) (hH : H = L^2)
    (l : P) : (1-u L) * smooth F H (rowProduct l) ≤ raw F (rowProduct l) := by
  let f (p : Pair) : ℤ := total p
  let w (p : Pair) := val l (location p) / √(den (total p))
  have hs := diagonal_smoothing (pairs F) f w hL hH
  have hn : 0 ≤ 1 - 1/(L:ℝ) := sub_nonneg.mpr (one_div_le_one_div_of_le
    zero_lt_one (show (1:ℝ) ≤ L by exact_mod_cast hL) |>.trans (by norm_num))
  have h := le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (sq_nonneg (mass (pairs F) f w 0))) hn) hs
  change _ ≤ collisions (pairs F) total (rowProduct l)
  have he : collisions (pairs F) total (rowProduct l) = collisions (pairs F) f
      (fun p q => w p * w q) := by
    simp [collisions, f, rowProduct, w]
  rw [he]
  refine Eq.trans_le ?_ h
  change (1-u L) * (collisions (pairs F ×ˢ range H) shifted (carry (rowProduct l)) /
    (H:ℝ)^2) = _
  have hx (p q : Shift) : slide f p = slide f q ↔ shifted p = shifted q := by
    simp only [slide, f, shifted]; omega
  simp only [collisions,hx,carry,rowProduct,w,u]

variable {α β : Type}

lemma map_edges (M : (β → β → ℝ) →ₗ[ℝ] ℝ) (l : List α) (f : α → β → β → ℝ) :
    M (fun p q => agg l fun a => f a p q) = agg l fun a => M (f a) := by
  induction l with
  | nil => exact map_zero M
  | cons a l ih =>
    simp only [agg_cons]
    rw [← ih, ← map_add]; rfl

lemma agg_zero (l : List α) : agg l (fun _ => 0) = 0 := by
  induction l <;> simp_all

lemma agg_nonneg (l : List α) (f : α → ℝ) (h : ∀ a, 0 ≤ f a) : 0 ≤ agg l f := by
  rw [← agg_zero l]
  exact agg_mono _ h

def bigDiag (d : Data) (F : Finset ℕ) :=
  agg d.high fun w => (pulse w).diagTerm F

lemma high_expand (d : Data) (M : Edge →ₗ[ℝ] ℝ) :
    M (highEdge d) = (agg d.high fun w => M (pulse w).edge) +
      agg d.product fun l => M (rowProduct l) := by
  rw [← map_edges, ← map_edges, ← map_add]; rfl

theorem smooth_raw (d : Data) (F : Finset ℕ) {L H : ℕ} (hL : 1 ≤ L) (hH : H = L^2) :
    (1-u L) * (bigDiag d F + blur F H (carry (highEdge d))) ≤ full d F := by
  change (1-u L) * (bigDiag d F + smooth F H (highEdge d)) ≤ raw F (highEdge d)
  rw [high_expand, high_expand, bigDiag, ← add_assoc, mul_add, ← agg_add,
    ← mul_agg, ← mul_agg]
  exact add_le_add (agg_mono _ (fun w => (pulse w).integrated_smoothing F hL hH))
    (agg_mono _ (smoothed_product F hL hH))

lemma blur_one {F : Finset ℕ} {N : ℕ} (hF : F ⊆ range N) (H : ℕ) :
    blur F H rowOne = blended F N H := by
  change collisions _ _ (fun p _ => 1/den (shifted p)) / (H:ℝ)^2 = _
  rw [collisions_count (shift_range hF H) (fun s => 1/den s), Finset.sum_div]
  refine sum_congr rfl fun s _ => ?_
  unfold meanReps
  rw [shifted_count]
  ring

lemma shifted_line (F : Finset ℕ) {H : ℕ} (hp : 0 < H) (p : P) :
    (∑ z ∈ pairs F ×ˢ range H, val p (location z.1)/den (total z.1)) / (H:ℝ) = line F p := by
  rw [sum_product_right]
  simp only [sum_const, card_range, nsmul_eq_mul, line]
  field_simp

lemma blur_affine {F : Finset ℕ} {N H K : ℕ} (hF : F ⊆ range N)
    (hf : Above F K) (hk : K ≤ N) (hp : 0 < H) (p : P) (r : ℝ) :
    2*r * line F p ≤ blur F H (rowAffine p) + r^2 * width K (2*N+H) := by
  let w (z : Shift) := val p (location z.1)/den (total z.1)
  have hr := shift_range hF H
  have he : line F p = ∑ s ∈ range (2*N+H),
      mass (pairs F ×ˢ range H) shifted w s / (H:ℝ) := by
    rw [← shifted_line F hp, ← Finset.sum_div, ← sum_fiberwise_of_maps_to hr w]
    rfl
  rw [he, Finset.mul_sum]
  change _ ≤ collisions (pairs F ×ˢ range H) shifted
    (fun z r => den (shifted z) * (w z * w r)) / (H:ℝ)^2 + _
  rw [collisions_group hr w den, Finset.sum_div]
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left
    (invAt_le (show K ≤ 2*N+H by omega)) (sq_nonneg r)) _)
  rw [Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  by_cases hs : K ≤ s
  case neg =>
    rw [hf.mass_zero (not_le.mp hs), invAt, ite_eq_right hs]
    simp
  rw [invAt,ite_eq_left hs]
  have hd := den_pos s
  apply le_of_mul_le_mul_left _ hd
  let x := mass (pairs F ×ˢ range H) shifted w s
  have hx := sq_nonneg (den s*x - r*(H:ℝ))
  unfold x at hx
  field_simp
  linarith only [hx]

end Erdos749.Angular
