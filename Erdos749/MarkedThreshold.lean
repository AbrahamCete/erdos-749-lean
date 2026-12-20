import Erdos749.MarkedFive
import Erdos749.MarkedProjection

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Cubic
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Marked

/-! The exact threshold for *marked* three-hit inclusion marginals is
five strict pairs, despite four being sufficient for scalar moments. -/

variable {n : ℕ}

def fiveWeights (n : ℕ) :=
  invert (slots n) (entry (rates n) (adjust n))

lemma five_top (n) (S : Finset ℕ) (hs : 5 < S.card) : fiveWeights n S = 0 := by
  rw [fiveWeights,invert]
  refine sum_eq_zero fun T ht => ?_
  have h := hs.trans_le (card_le_card (mem_filter.mp ht).2)
  simp [entry,adjust_top n _ h]

lemma five_empty (h : elem (rates n) (slots n) 4 ≠ 0) : fiveWeights n ∅ = 0 := by
  rw [fiveWeights,invert_coeff _ _ (empty_subset _) (adjust_top _)]
  simp [coeff_zero n h]

lemma five_match (n : ℕ) (U) (hu : U ⊆ slots n) (hc : U.card ≤ 3) :
    ∑ S ∈ (slots n).powerset, fiveWeights n S * test U S = (profile mu).cost n U := by
  rw [fiveWeights,marginal hu]
  simp [entry,adjust,show U.card ≠ 4 by omega,base,hc,rates,Coin.cost]

lemma five_late : ∀ᶠ n in atTop, Law (profile mu) 5 n (fiveWeights n) ∧ fiveWeights n ∅ = 0 := by
  have hp : 0 < limitE mu 4 := by norm_num [limitE,mu,Nat.factorial]
  filter_upwards [positive_late,(full_limit mu_pos 4).eventually (lt_mem_nhds hp)] with n hn he
  have hz := five_empty (n := n) (ne_of_gt he)
  refine ⟨⟨?_,fun S _ hs => five_top n S hs,five_match n⟩,hz⟩
  intro S hs
  by_cases hh : 5 < S.card
  · rw [five_top n S hh]
  by_cases hu : S = ∅
  · rw [hu,hz]
  rw [fiveWeights,invert_coeff _ _ hs (adjust_top n)]
  exact mul_nonneg (prod_nonneg fun _ _ => Coin.prob_pos _ _ _)
    (hn _ (mem_Icc.mpr ⟨card_pos.mpr (nonempty_iff_ne_empty.mpr hu),le_of_not_gt hh⟩)
      S hs (le_of_not_gt hh)).le

lemma vanishes (u : ℝ) : Tendsto (profile u).p atTop (𝓝 0) := by
  have ht := central_zero.const_mul (√(2*u))
  rw [mul_zero] at ht
  exact squeeze_zero (profile u).pos (fun _ => min_le_right _ _) ht

theorem threshold (g : ℕ) : Possible g ↔ 5 ≤ g := by
  constructor
  · exact fun h => le_of_not_gt fun hg => not_four (by omega : g ≤ 4) h
  · intro hg
    refine ⟨profile mu,vanishes mu,?_⟩
    filter_upwards [five_late] with n hn
    obtain ⟨h,hh⟩ := hn
    exact ⟨_,⟨h.pos,fun _ hs hc => h.cap _ hs (hg.trans_lt hc),h.match3⟩,hh⟩

end Erdos749.Moment.Marked
