import Erdos749.MosaicSwap
import Erdos749.MosaicRatio

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Mosaic

/-! The reference load changes by O((Rσ)^2) even for a
completely adversarial set of R prescribed vertices. -/

variable {X Y S T U : V} {n i j m R L : ℕ} {a : Coin} {δ σ : ℝ}

def loss (R : ℕ) (σ : ℝ) := ((R:ℝ)+1)*σ

lemma loss_pos (R : ℕ) (hs : 0 < σ) : 0 < loss R σ := by
  unfold loss;positivity

lemma Sparse.pair (h : Sparse a δ σ) (n i) : a.prob n i ≤ σ^2 := by
  rw [Coin.prob,sq]
  exact mul_le_mul (h.pointwise _) (h.pointwise _) (a.pos _) h.size_pos.le

lemma tally (S T : V) {b : ℝ} (hb : 0 ≤ b) :
    (∑ i ∈ S, if i ∈ T then b else 0) ≤ T.card * b := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (card_le_card fun _ h => (mem_filter.mp h).2)) hb

lemma Sparse.load_step (h : Sparse a δ σ) (hx : X ⊆ Y) (hy : Y ⊆ X ∪ U)
    (hc : Y.card ≤ R) (hu : U.card ≤ 2) (n) :
    |load a X n - load a Y n| ≤ 32*loss R σ ^ 2 := by
  have he (i) (hi : i ∈ slots n) :
      |a.prob n i * impact X (extend n i X) n - a.prob n i * impact Y (extend n i Y) n| ≤
        if i ∈ trouble U Y n then σ^2 else 0 := by
    split
    · have h₁ := impact_bounds (grow X n i) n
      have h₂ := impact_bounds (grow Y n i) n
      rw [← mul_sub,abs_mul,abs_of_nonneg (a.prob_pos _ _)]
      exact (mul_le_of_le_one_right (a.prob_pos _ _) (abs_le.mpr (by constructor <;> linarith))).trans
        (h.pair n i)
    next ht =>
      rw [swap_impact hx hy hi ht,sub_self,abs_zero]
  rw [load,load,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum he).trans
  have hh : ((trouble U Y n).card:ℝ) ≤ 32*(R+1:ℝ)^2 := by exact_mod_cast trouble_size hc hu n
  apply (tally _ _ (sq_nonneg _)).trans
  exact (mul_le_mul_of_nonneg_right hh (sq_nonneg σ)).trans_eq (by unfold loss;ring)

lemma Sparse.load_change (h : Sparse a δ σ) (hc : (extend n i X).card ≤ R)
    (hl : loss R σ ≤ 1) (m) : |load a X m - load a (extend n i X) m| ≤ 32*loss R σ := by
  have hu : (Localize.duo n i).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have he := h.load_step (grow _ _ _) (subset_refl _) hc hu m
  have hh := loss_pos R h.size_pos
  exact he.trans (by nlinarith)

lemma Sparse.load_bound (h : Sparse a δ σ) (X : V) (n) : load a X n ≤ 2 :=
  (load_bounds a X n).2.trans (h.uniform n)

def factors (a : Coin) (T X : V) := ∏ n ∈ T, ratio (r X n) (load a X n)

lemma factors_bound (h : Sparse a δ σ) (T X) :
    |factors a T X| ≤ (64:ℝ)^T.card := by
  rw [factors,abs_prod,← prod_const]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun n _ =>
    ratio_bound _ (load_bounds a X n).1 (h.load_bound X n)

lemma factors_lower (h : Sparse a δ σ) (hs : Safe X) (hw : wt a X ≠ 0)
    (T : V) : (δ^2)^T.card ≤ factors a T X := by
  rw [factors,← prod_const]
  refine prod_le_prod₀ (fun _ _ => sq_nonneg _) fun n _ =>
    ratio_lower (hs n) h.pos h.small (load_bounds a X n).1
      ((load_bounds a X n).2.trans (h.total n)) ?_
  intro hn
  rw [r,ordered] at hn
  have he : n%2 = 0 ∧ n/2 ∈ X := by
    unfold diag at hn
    split_ifs at hn <;> first | assumption | omega
  have hh := h.mid (n/2) (fun hg => hw (prod_eq_zero he.2 hg))
  rw [show 2*(n/2)=n by omega] at hh
  exact (load_bounds a X n).2.trans hh

end Erdos749.Moment.Mosaic
