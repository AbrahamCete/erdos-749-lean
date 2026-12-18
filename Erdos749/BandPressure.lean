import Erdos749.CrossBudget

open Finset MeasureTheory Real Filter AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Angular

/-!
Localization to any multiplicative interval [K,N). The only charge
below the window is the normalized square of the old population.
-/

def maxPay (g : ℕ) := 4 * (g:ℝ) + beta g ^ 2

lemma maxPay_nn (g : ℕ) : 0 ≤ maxPay g := by unfold maxPay; positivity

lemma payment_le (g k : ℕ) : payment g k ≤ maxPay g := by
  unfold payment
  split
  · exact maxPay_nn g
  · apply max_le (le_add_of_nonneg_right (sq_nonneg _))
    unfold charge
    linarith only [sq_nonneg ((k:ℝ) - beta g),sq_nonneg (k:ℝ),sq_nonneg (beta g),
      Nat.cast_nonneg (α := ℝ) g]

lemma penalty_mono (g : ℕ) : Monotone (penalty g) := by
  intro i j h
  by_cases hk : 2*g+2 ≤ i
  · rw [penalty,penalty,ite_eq_left hk,ite_eq_left (hk.trans h)]
    have hi : 2*(g:ℝ)+2 ≤ i := by exact_mod_cast hk
    have hh : (i:ℝ) ≤ j := by exact_mod_cast h
    exact mul_le_mul (by linarith) (by linarith) (by linarith)
      (by linarith [Nat.cast_nonneg (α := ℝ) g])
  · rw [penalty,ite_eq_right hk]
    exact penalty_ge _ _

lemma core_pressure (A : Set ℕ) (g M : ℕ) {K N : ℕ} (hk : K ≤ N) :
    pressure g M A N - pressure g M A K ≤ pressure g M (core A K N) N +
      maxPay g * (∑ s ∈ range N, miss A K N s) := by
  let B := core A K N
  have hh : logPayment A g N - logPayment A g K ≤ logPayment B g N +
      maxPay g * (∑ s ∈ range N, miss A K N s) := by
    rw [logPayment,logPayment,← sum_Ico_eq_sub _ hk,logPayment,Finset.mul_sum,
      ← sum_add_distrib]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show Ico K N ⊆ range N from fun _ hs => mem_range.mpr (mem_Ico.mp hs).2)
      (fun s _ _ => add_nonneg (div_nonneg (payment_nn _ _) (den_pos _).le)
        (mul_nonneg (maxPay_nn _) (miss_nn _ _ _ _))))
    refine sum_le_sum fun s hs => ?_
    by_cases h : sumRep A s = sumRep B s
    · rw [h]
      exact le_add_of_nonneg_right (mul_nonneg (maxPay_nn _) (miss_nn _ _ _ _))
    · apply le_trans _ (le_add_of_nonneg_left (div_nonneg (payment_nn _ _) (den_pos _).le))
      rw [div_eq_mul_one_div]
      exact mul_le_mul (payment_le _ _) (miss_pay (mem_Ico.mp hs).1 h)
        (one_div_pos.mpr (den_pos _)).le (maxPay_nn _)
  have he : logPenalty B g K = 0 := by
    refine sum_eq_zero fun s hs => ?_
    have h := low_empty (A := B) (fun _ hx => hx.2.1) (mem_range.mp hs)
    rw [h.1,penalty,ite_eq_right (by omega),zero_div]
  have hp : logPenalty B g N ≤ logPenalty A g N - logPenalty A g K := by
    rw [← sub_zero (logPenalty B g N),← he,logPenalty,logPenalty,logPenalty,logPenalty,
      ← sum_Ico_eq_sub _ hk,← sum_Ico_eq_sub _ hk]
    refine sum_le_sum fun s _ => div_le_div_of_nonneg_right (penalty_mono _ ?_) (den_pos _).le
    rw [sumRep_eq,sumRep_eq]
    exact card_le_card (sub_core _ _ _ _)
  unfold B at hh hp
  unfold pressure
  linarith only [hh,mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 1 + 1/(M:ℝ))]

/-- Cap-free, moving-window estimate. Neither the set nor either endpoint
need be fixed beforehand. The endpoint charge is O(1) under any global
representation cap, with no regularity or lower bound on A required. -/
theorem pressure_window {d : Data} {g M : ℕ} (h : d.Limited g M)
    {p : ℝ} (hp : (d.cost:ℝ) < p * d.scale) :
    ∃ B ≥ (0:ℝ), ∀ (A : Set ℕ) {K N : ℕ}, K ≤ N →
      pressure g M A N - pressure g M A K ≤ p * width K N + B * (1 + endpoint A K) := by
  obtain ⟨δ,hδ,C,hC⟩ := restricted_pressure h hp
  let D := maxPay g
  have hD : 0 ≤ D := maxPay_nn _
  let B := max (max (C+2*D) 0) (D+2*D^2/δ)
  have hb : C+2*D ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
  have he : D+2*D^2/δ ≤ B := le_max_right _ _
  refine ⟨B,le_trans (le_max_right _ _) (le_max_left _ _),?_⟩
  intro A K N hk
  have hx := hC (A := core A K N) (fun _ ht => ht.2.1) hk
  apply (core_pressure A g M hk).trans
  change _ + D * _ ≤ _
  linarith only [hx,hb,mul_le_mul_of_nonneg_right he (endpoint_nn A K),
    miss_absorbed A K N hD hδ]

end Erdos749.Angular
