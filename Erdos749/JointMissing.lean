import Erdos749.JointReverse
import Erdos749.JointBudget

open Finset Real AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Joint

variable {n d s N : ℕ} {f : Finset ℕ → ℝ} (b : Coin)

lemma sample_point (h : Cube n d f) (s) (F B : Finset ℕ) (hb : B ⊆ slots n) :
    |f F| ≤ |f F| * 2^(d+s) * (1/2:ℝ)^B.card +
      ∑ U ∈ (slots n).powerset, if U ⊆ B then
        (if s ≤ U.card then 2^U.card * |f (F ∪ ends n U)| else 0) else 0 := by
  by_cases hh : d+s ≤ B.card
  · apply le_add_of_nonneg_of_le (by positivity)
    apply le_trans (distant h F hb hh)
    conv_rhs => rw [← sum_filter]
    refine le_of_eq (sum_congr ?_ fun _ _ => rfl)
    ext U
    simp only [mem_filter,mem_powerset]
    exact ⟨fun h => ⟨h.trans hb,h⟩,fun h => h.2⟩
  · apply le_add_of_le_of_nonneg _ (sum_nonneg fun _ _ => by split_ifs <;> positivity)
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (abs_nonneg _)

lemma sample (h : Cube n d f) (hm : 8*((d:ℝ)+s+1) ≤ b.total n) (F : Finset ℕ) :
    2^s * |f F| ≤ 2 * ∑ U ∈ (slots n).powerset, b.cost n U * |f (F ∪ ends n U)| := by
  let g (U : Finset ℕ) := if s ≤ U.card then 2^U.card * |f (F ∪ ends n U)| else 0
  have he := (quarter b n).mono_on (slots n) (sample_point h s F)
  rw [Coin.const, Coin.add, Coin.scale, Coin.sum _ _ _ (fun U B => if U ⊆ B then g U else 0)] at he
  have hu : 2^s * ∑ U ∈ (slots n).powerset,
        (quarter b n).E (slots n) (fun B => if U ⊆ B then g U else 0) ≤
      ∑ U ∈ (slots n).powerset, b.cost n U * |f (F ∪ ends n U)| := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun U hU => ?_
    rw [Coin.indicator _ (mem_powerset.mp hU),quarter_cost]
    unfold g
    split
    · next hs =>
      apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs)
        (mul_nonneg (div_nonneg (b.cost_pos n U) (by positivity)) (by positivity)))
      rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]
      exact le_of_eq (by field_simp)
    · rw [mul_zero,mul_zero]
      exact mul_nonneg (b.cost_pos n U) (abs_nonneg _)
  have ht := mul_le_mul_of_nonneg_left (quarter_budget b hm) (abs_nonneg (f F))
  have hx := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (2:ℝ)^s)
  have hy := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (2:ℝ)^s)
  linarith only [hu,hx,hy]

def receipt (n) (f : Finset ℕ → ℝ) (U F : Finset ℕ) :=
  if hits n F = U then |f F| else 0

lemma receipt_pos (n f U F) : 0 ≤ receipt n f U F := by
  unfold receipt; split <;> positivity

lemma empty_bill (h : Cube n d f) (hm : 8*((d:ℝ)+s+1) ≤ b.total n) (F) :
    2^s * miss n f F ≤ 2 * ∑ U ∈ (slots n).powerset,
      b.cost n U * receipt n f U (F ∪ ends n U) := by
  by_cases he : hits n F = ∅
  · rw [miss,ite_eq_left he]
    apply (sample b h hm F).trans
    apply le_of_eq
    congr 1
    refine sum_congr rfl fun U hU => ?_
    simp [receipt,hits_add F (mem_powerset.mp hU),he]
  · rw [miss,ite_eq_right he,mul_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun U _ =>
      mul_nonneg (b.cost_pos n U) (receipt_pos _ _ _ _))

theorem missing (h : Cube n d f) (hm : 8*((d:ℝ)+s+1) ≤ b.total n) (hn : n < N) :
    2^s * b.E (range N) (miss n f) ≤ 2 * b.E (range N) (fun F => |f F|) := by
  have he := b.mono (range N) (empty_bill b h hm)
  rw [Coin.scale,Coin.scale,Coin.sum _ _ _
    (fun U F => b.cost n U * receipt n f U (F ∪ ends n U))] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hs : (fun F => |f F|) = fun F => ∑ U ∈ (slots n).powerset, receipt n f U F := by
    funext F
    simp [receipt,hits_sub,eq_comm]
  rw [hs,Coin.sum _ _ _ (receipt n f)]
  refine sum_le_sum fun U hu => ?_
  have hU := mem_powerset.mp hu
  rw [Coin.scale, Coin.cost, show (∏ i ∈ U, b.prob n i) = ∏ i ∈ ends n U, b.p i from
    (ends_prod hU b.p).symm, ← Coin.force b (ends_range hn hU) (receipt n f U)]
  apply b.mono
  intro F
  split
  · exact le_rfl
  · exact receipt_pos _ _ _ _

end Erdos749.Moment.Joint
