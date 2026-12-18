import Erdos749.PrefixCost

open Finset MeasureTheory Real Filter AdditiveCombinatorics
open scoped Pointwise Classical
noncomputable section
namespace Erdos749

/-!
A uniform *upper natural density* obstruction. In particular there is a
single positive constant, independent even of the starting point of the
eventual cap, that is missed by every such sumset in all long prefixes.
-/

lemma large_window {N L : ℕ} (h : 2*(L+1) ≤ N) :
    ∃ K : ℕ, 2*K ≤ N ∧ log (pt L) ≤ Angular.width K N ∧
      (N:ℝ) ≤ (2*((L:ℝ)+1)) * pt K := by
  let R := 2*(L+1)
  have hr : 0 < R := by unfold R; omega
  let K := N/R
  have hk : 1 ≤ K := (Nat.le_div_iff_mul_le hr).mpr (by simpa [R] using h)
  have h₁ : K*R ≤ N := Nat.div_mul_le_self _ _
  have h₂ : N < (K+1)*R := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self _)
  have ht : (L+1)*(K+1) ≤ N+1 := by unfold R at *; nlinarith
  refine ⟨K,by unfold R at h₁; nlinarith,?_,?_⟩
  · rw [Angular.width,le_sub_iff_add_le,← log_mul (pt_pos L).ne' (pt_pos K).ne']
    apply log_le_log (mul_pos (pt_pos _) (pt_pos _))
    unfold pt
    exact_mod_cast ht
  · unfold pt
    have hh : N ≤ 2*(L+1)*(K+1) := by unfold R at h₂; nlinarith
    exact_mod_cast hh

/-- Every sufficiently long prefix pays a positive *arithmetic*
proportion in holes or quadratic excess. The quantifiers are uniform
over all sets, including arbitrary finite examples at that cutoff. -/
theorem prefix_dichotomy :
    ∃ δ > (0:ℝ), ∀ᶠ N in atTop, ∀ A : Set ℕ,
      δ * N ≤ preCount (A+A)ᶜ N + ∑ s ∈ range N, penalty 3 (sumRep A s) := by
  obtain ⟨B,hB,hb⟩ := log_cost
  obtain ⟨L,hL⟩ := (log_tendsto.eventually_gt_atTop (1000*(16*B+1))).exists
  refine ⟨1 / (2*((L:ℝ)+1)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*(L+1))] with N hn A
  obtain ⟨K,hK,hw,ht⟩ := large_window hn
  have hh : 1 ≤ prefixCost A N / pt K := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+B by positivity)
    linarith only [hL,hw,hb A hK,hB]
  change _ ≤ prefixCost A N
  refine le_trans ?_ ((one_le_div (pt_pos _)).mp hh)
  rw [one_div_mul_eq_div,div_le_iff₀ (by positivity)]
  linarith only [ht]

lemma count_complement (S : Set ℕ) (N : ℕ) :
    preCount S N + preCount Sᶜ N = N := by
  rw [← sum_hit,← sum_hit,← sum_add_distrib]
  have h (s : ℕ) : hit S s + hit Sᶜ s = 1 := by
    by_cases hs : s ∈ S <;> simp [hit,hs]
  simp [h]

lemma heavy_cap {A : Set ℕ} (ha : ∀ᶠ n in atTop, sumRep A n ≤ 7) :
    ∃ D : ℝ, ∀ N, heavyCost A N ≤ D := by
  have h : ∀ᶠ n in atTop, penalty 3 (sumRep A n) ≤ 0 := by
    filter_upwards [ha] with n hn
    rw [penalty,ite_eq_right (by omega)]
  simpa only [heavyCost,sum_const_zero,zero_add] using eventual_sum_le h

/-- A single δ works for all A with eventual ordered cap seven.
This is an upper **natural**, not just upper logarithmic, density gap. -/
theorem upper_gap_seven :
    ∃ δ > (0:ℝ), ∀ A : Set ℕ, (∀ᶠ n in atTop, sumRep A n ≤ 7) →
      (A+A).upperDensity ≤ 1 - δ := by
  obtain ⟨δ,hd,h⟩ := prefix_dichotomy
  refine ⟨δ/2,half_pos hd,?_⟩
  intro A ha
  obtain ⟨D,hD⟩ := heavy_cap ha
  have hl : ∀ᶠ N in atTop, 0 ≤ (A+A).partialDensity Set.univ N :=
    Eventually.of_forall fun N => by
      rw [partial_eq]
      exact div_nonneg (preCount_nn _ _) (Nat.cast_nonneg _)
  apply limsup_le_of_le (isBoundedUnder_of_eventually_ge hl).isCoboundedUnder_le
  filter_upwards [h,eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually_gt_atTop
    (2*D/δ)] with N hn hp ht
  have hw : δ * N ≤ prefixCost A N := hn A
  unfold prefixCost at hw
  rw [partial_eq,div_le_iff₀ (by positivity : 0 < (N:ℝ))]
  linarith only [hw,hD N,count_complement (A+A) N,(div_lt_iff₀ hd).mp ht]

theorem upper_density_one {A : Set ℕ} (h : (A+A).upperDensity = 1) :
    ∃ᶠ n in atTop, 8 ≤ sumRep A n := by
  intro hn
  obtain ⟨δ,hd,hδ⟩ := upper_gap_seven
  linarith only [hd,h,hδ A (hn.mono fun _ hi => by omega)]

end Erdos749
