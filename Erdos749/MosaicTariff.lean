import Erdos749.MosaicModel

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Mosaic

/-! Single-pair error tariff. O(R) old-endpoint choices cost σ
each. O(R²) other exceptional choices cost only σ² each. -/

variable {X Y S T F : V} {n i j m R L : ℕ} {a : Coin} {δ σ : ℝ}

def tariff (a : Coin) (R : ℕ) (σ : ℝ) (T X : V) (n i : ℕ) :=
  2*loss R σ*a.prob n i + (if i ∈ banned ∅ X n then 3*σ else 0) +
    if i ∈ banned T X n then 3*σ^2 else 0

lemma tariff_le (h : Sparse a δ σ) (R T X n i) :
    2*loss R σ*a.prob n i ≤ tariff a R σ T X n i ∧
    (i ∈ banned ∅ X n → 3*σ ≤ tariff a R σ T X n i) ∧
    (i ∈ banned T X n → 3*σ^2 ≤ tariff a R σ T X n i) := by
  have hh := h.size_pos
  have he := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (loss_pos R hh).le) (a.prob_pos n i)
  unfold tariff
  split_ifs <;> refine ⟨?_,?_,?_⟩ <;> intros <;> first | linarith [sq_nonneg σ] | contradiction

lemma sum_tariff (h : Sparse a δ σ) (ht : T.card ≤ R) (hx : X.card ≤ R)
    (hl : loss R σ ≤ 1) (n) :
    ∑ i ∈ slots n, tariff a R σ T X n i ≤ 64*loss R σ := by
  have ho : ((banned ∅ X n).card:ℝ) ≤ 2*(R+1:ℝ) := by
    have hh := banned_size ∅ X n
    simp only [card_empty,zero_mul,add_zero] at hh
    exact_mod_cast (show (banned ∅ X n).card ≤ 2*(R+1) by omega)
  have hc : ((banned T X n).card:ℝ) ≤ 4*(R+1:ℝ)^2 := by
    have hh := banned_size T X n
    exact_mod_cast (show (banned T X n).card ≤ 4*(R+1)^2 by nlinarith [Nat.mul_le_mul ht hx])
  have hs := h.size_pos
  have hg := loss_pos R hs
  unfold tariff
  rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum]
  have ha := (tally (slots n) (banned ∅ X n) (by positivity : 0 ≤ 3*σ)).trans
    (mul_le_mul_of_nonneg_right ho (by positivity))
  have hb := (tally (slots n) (banned T X n) (by positivity : 0 ≤ 3*σ^2)).trans
    (mul_le_mul_of_nonneg_right hc (by positivity))
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h.uniform n)
    (by positivity : 0 ≤ 2*loss R σ)) ha) hb).trans
  have he : loss R σ ^ 2 ≤ loss R σ := by nlinarith
  unfold loss at *
  linarith only [he,hg]

end Erdos749.Moment.Mosaic
