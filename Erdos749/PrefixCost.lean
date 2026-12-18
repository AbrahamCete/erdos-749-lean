import Erdos749.Tail

open Finset MeasureTheory Real Filter AdditiveCombinatorics
open scoped Pointwise Classical
noncomputable section
namespace Erdos749

/-!
A fixed *arithmetic* proportion of every sufficiently long prefix must
be paid in holes or squared excess above seven. This statement has no
boundedness hypothesis. In particular its cutoff is uniform in A.
-/

/-- Total quadratic cost over r ≥ 8, without harmonic weights. -/
def heavyCost (A : Set ℕ) (N : ℕ) := ∑ s ∈ range N, penalty 3 (sumRep A s)

def prefixCost (A : Set ℕ) (N : ℕ) := preCount (A+A)ᶜ N + heavyCost A N

lemma heavyCost_nn (A : Set ℕ) (N : ℕ) : 0 ≤ heavyCost A N :=
  sum_nonneg fun _ _ => penalty_ge _ _

lemma prefixCost_nn (A : Set ℕ) (N : ℕ) : 0 ≤ prefixCost A N :=
  add_nonneg (preCount_nn _ _) (heavyCost_nn _ _)

lemma rep_control (k : ℕ) : (k:ℝ) ≤ 7 + penalty 3 k := by
  by_cases h : k ≤ 7
  · exact (show (k:ℝ) ≤ 7 by exact_mod_cast h).trans (le_add_of_nonneg_right (penalty_ge _ _))
  rw [penalty,ite_eq_left (by omega)]
  have hk : (8:ℝ) ≤ k := by exact_mod_cast (show 8 ≤ k by omega)
  push_cast
  nlinarith

lemma endpoint_cost (A : Set ℕ) {K N : ℕ} (h : 2*K ≤ N) :
    Angular.endpoint A K ≤ 14 + prefixCost A N / pt K := by
  have he : preCount A K ^ 2 = ∑ s ∈ range (2*K), reps (box A K) s := by
    have hh := sum_reps (box_range A K) (fun _ => 1)
    simpa [pairs,preCount,sq] using hh
  have ht := sum_le_sum (s := range (2*K)) fun s _ => (reps_le A s K).trans
    (rep_control (sumRep A s))
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at ht
  have hh : ∑ s ∈ range (2*K), penalty 3 (sumRep A s) ≤ prefixCost A N :=
    (sum_le_sum_of_subset_of_nonneg (range_mono h) (fun s _ _ =>
      penalty_ge 3 (sumRep A s))).trans (le_add_of_nonneg_left (preCount_nn _ _))
  rw [Angular.endpoint,he,div_le_iff₀ (pt_pos _),add_mul,div_mul_cancel₀ _ (pt_pos _).ne']
  push_cast at ht
  unfold pt
  linarith only [ht,hh]

lemma window_to_count (f : ℕ → ℝ) (hf : ∀ s, 0 ≤ f s) (K N : ℕ) :
    ∑ s ∈ Ico K N, f s / den s ≤ (∑ s ∈ range N, f s) / pt K := by
  rw [Finset.sum_div]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show Ico K N ⊆ range N from fun _ hs => mem_range.mpr (mem_Ico.mp hs).2)
    (fun s _ _ => div_nonneg (hf s) (pt_pos _).le))
  refine sum_le_sum fun s hs => div_le_div_of_nonneg_left (hf _) (pt_pos _) ?_
  have h : (K:ℝ) ≤ s := by exact_mod_cast (mem_Ico.mp hs).1
  unfold pt den
  linarith only [h]

lemma window_payment_le (A : Set ℕ) (K N : ℕ) :
    window (A+A)ᶜ K N + (1001/12000) *
      (∑ s ∈ Ico K N, penalty 3 (sumRep A s) / den s) ≤ prefixCost A N / pt K := by
  have hh := window_to_count (hit (A+A)ᶜ) (hit_nn _) K N
  rw [sum_hit] at hh
  rw [prefixCost,heavyCost,add_div]
  refine add_le_add hh ?_
  apply le_trans _ (window_to_count (fun s => penalty 3 (sumRep A s)) (fun _ => penalty_ge _ _) K N)
  exact mul_le_of_le_one_left
    (sum_nonneg fun _ _ => div_nonneg (penalty_ge _ _) (den_pos _).le) (by norm_num)

lemma window_nn (S : Set ℕ) (K N : ℕ) : 0 ≤ window S K N :=
  sum_nonneg fun _ _ => div_nonneg (hit_nn _ _) (den_pos _).le

lemma log_cost :
    ∃ B ≥ (0:ℝ), ∀ (A : Set ℕ) {K N : ℕ}, 2*K ≤ N →
      (7/1000) * Angular.width K N ≤
        15*B + (1+B) * (prefixCost A N / pt K) := by
  obtain ⟨B,hB,hb⟩ := window_hole_tail (show Angular.sevenBound < 993/1000 by
    rw [← Angular.seven_exact]; exact Angular.seven_price)
  refine ⟨B,hB,?_⟩
  intro A K N hk
  unfold Angular.width
  linarith only [hb A (show K ≤ N by omega),window_nn (level A 4) K N,
    window_payment_le A K N,mul_le_mul_of_nonneg_left (endpoint_cost A hk) hB]

end Erdos749
