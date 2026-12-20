import Erdos749.MarkedRetain

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Cubic
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Marked

/-! On every selected block, each unit of previously accumulated vertex
energy has to be paid for again in the expected number of holes. -/

variable {a : Coin} {H : Seq} {K P : ℝ} {B x : ℕ}

namespace Block

variable (b : Block a H K P B x)
include b

lemma lower : en B a.p ≤ 64*P^2 * ∑ n ∈ targets a P B x, powers a 2 n := by
  calc
    _ ≤ 64*P^2 * ∑ i ∈ range B, ∑ j ∈ kept a P B x i, (a.p i * a.p j)^2 := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun i _ => ?_
      simp only [mul_pow,← Finset.mul_sum]
      linarith only [mul_le_mul_of_nonneg_left (b.kept_energy i) (sq_nonneg (a.p i))]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold powers
      rw [sum_sigma',sum_sigma']
      refine sum_le_sum_of_injOn (fun p => ⟨p.1+p.2,p.1⟩) ?_ ?_ ?_ (fun _ _ _ => sq_nonneg _)
      · intro p _ q _ he
        have h1 := congrArg Sigma.fst he
        have h2 := congrArg (fun r : Σ _ : ℕ, ℕ => r.2) he
        cases p
        cases q
        simp only at h1 h2
        congr 1; omega
      · apply image_subset_iff.mpr
        intro p hp
        obtain ⟨hi,hj⟩ := mem_sigma.mp hp
        exact mem_sigma.mpr (translate (mem_range.mp hi) b.gap hj)
      · intro p _
        simp [Coin.prob]

lemma upper : (∑ n ∈ targets a P B x, powers a 2 n) ≤
    160*P^18 + 24*(budget H (width x) - budget H B) := by
  have ht : targets a P B x ⊆ Ico B (width x) := filter_subset _ _
  have hx := b.xpos
  have hc : ((targets a P B x).card:ℝ) ≤ 4*(x:ℝ)^2 := by
    have hh : targets a P B x ⊆ range (4*x^2) := fun _ h => mem_range.mpr (mem_Ico.mp (ht h)).2
    exact_mod_cast (card_le_card hh).trans_eq (card_range _)
  have he := sum_le_sum (s := targets a P B x) fun _ hn =>
    b.toSpec.good (mem_filter.mp hn).2.1 (mem_filter.mp hn).2.2
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← Finset.mul_sum] at he
  refine he.trans (add_le_add ?_ ?_)
  · refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
    unfold cutoff
    field_simp
    ring
  · rw [budget,budget,← sum_Ico_eq_sub _ b.sub]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ht
      fun _ _ _ => b.pos _) (by norm_num)

lemma debt : en B a.p ≤ 64*P^2*(160*P^18 + 24*(budget H (width x)-budget H B)) :=
  b.lower.trans (mul_le_mul_of_nonneg_left b.upper (by positivity))

end Block

end Erdos749.Moment.Marked
