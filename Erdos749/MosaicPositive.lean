import Erdos749.MosaicPins

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Mosaic

/-! The quantitative positivity criterion is exponential only in
the number s of tested targets. It is linear in the number R of
involved vertices, with no minimum prescribed mass. -/

variable {a : Coin} {δ σ η : ℝ} {T X D F : V} {s R L : ℕ}

structure Stock (a : Coin) (s R : ℕ) (δ σ : ℝ) : Prop
    extends Sparse a δ σ where
  room : 3*amt R σ (5*s) ≤ (δ^2)^s

lemma Stock.small_loss (h : Stock a s R δ σ) : 3*loss R σ ≤ 1 := by
  have he := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 64) (n := 5*s)
  have hh := pow_le_one₀ (sq_nonneg δ)
    (show δ^2 ≤ 1 by nlinarith [h.pos,h.small]) (n := s)
  have hu := h.room.trans hh
  unfold amt at hu
  linarith only [hu,mul_le_mul_of_nonneg_right he (loss_pos R h.size_pos).le]

lemma main_lower (h : Sparse a δ σ) (ht : T.card ≤ s) (hs : Safe X) :
    (δ^2)^s * weight a X ≤ main a T X := by
  by_cases hw : wt a X = 0
  · simp [main,weight,hw]
  rw [main,mul_comm]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_of_le_one (sq_nonneg δ) (by nlinarith [h.pos,h.small]) ht).trans
      (factors_lower h hs hw T)) (weight_nonneg a X)

lemma Stock.positive_atom (h : Stock a s R δ σ) (ht : T ⊆ range L) (hs : T.card ≤ s)
    (hx : X ⊆ range L) (hd : D ⊆ range L) (ha : Disjoint D X)
    (hc : X.card + 8*T.card + D.card ≤ R) :
    0 ≤ E a R (range L) (atom T D X) := by
  by_cases hf : Safe X
  · have hg := atom_error h.toSparse h.small_loss ht hx hd ha hc
    have hu : 64^order T 0 * charge R σ D ≤ (δ^2)^s := by
      apply le_trans _ h.room
      have hh := charge_le (D := D) h.size_pos (show D.card ≤ R by omega)
      apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (64:ℝ)^order T 0)).trans
      rw [mul_left_comm,← amt]
      exact mul_le_mul_of_nonneg_left (amt_le _ h.size_pos (by unfold order;omega)) (by norm_num)
    have he := main_lower h.toSparse hs hf
    linarith only [(abs_le.mp hg).1,he,mul_le_mul_of_nonneg_right hu (weight_nonneg a X)]
  have he (F : V) (_ : F ⊆ range L) (hg : Safe F) : atom T D X F = (0:M) F :=
    ite_eq_right (fun g => hf (fun n => (rmono g.1.1 n).trans (hg n)))
  rw [restrict a he,map_zero]

end Erdos749.Moment.Mosaic
