import Erdos749.BandPressure
import Erdos749.Angular

open Finset MeasureTheory Real Filter AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Angular

/-!
Explicit versions of the moving-window inequalities. The left endpoint
charge is bounded uniformly under a global cap. A finite exceptional prefix
only changes the additive constant, not the slope.
-/

theorem reward_window {d : Data} {g M : ℕ} (h : d.Limited g M)
    {p : ℝ} (hp : ceiling d g < p) :
    ∃ B ≥ (0:ℝ), ∀ (A : Set ℕ) {K N : ℕ}, K ≤ N →
      (∑ s ∈ Ico K N, Erdos749.payment g (sumRep A s) / den s) ≤
      4*g*p * width K N + B * (1 + endpoint A K) +
        (1+1/(M:ℝ)) * (∑ s ∈ Ico K N, penalty g (sumRep A s) / den s) := by
  obtain ⟨B,hB,hb⟩ := pressure_window h (ceiling_price h hp)
  refine ⟨B,hB,?_⟩
  intro A K N hk
  have hh := hb A hk
  rw [sum_Ico_eq_sub _ hk,sum_Ico_eq_sub _ hk]
  unfold pressure logPayment logPenalty at hh
  linarith only [hh]

theorem endpoint_bound {A : Set ℕ} {C : ℝ} (hc : GlobalCap A C) (K : ℕ) :
    endpoint A K ≤ 2*C := by
  rw [endpoint,div_le_iff₀ (pt_pos _)]
  unfold pt
  linarith only [preCount_sq hc K,hc.nn]

/-- Every window gets the same additive constant. -/
theorem reward_eventual {A : Set ℕ} {d : Data} {g M : ℕ} (h : d.Limited g M)
    (ha : ∀ᶠ n in atTop, sumRep A n ≤ 2*g+1) {p : ℝ} (hp : ceiling d g < p) :
    ∃ B : ℝ, ∀ K N : ℕ, K ≤ N →
      (∑ s ∈ Ico K N, Erdos749.payment g (sumRep A s) / den s) ≤
      4*g*p * width K N + B := by
  obtain ⟨C,hC⟩ := global_of_eventual (A := A) (C := ((2*g+1:ℕ):ℝ))
    (ha.mono fun _ hs => by exact_mod_cast hs)
  have hz : ∀ᶠ n in atTop, penalty g (sumRep A n) / den n ≤ (0:ℝ) := by
    filter_upwards [ha] with n hn
    rw [penalty,ite_eq_right (by omega),zero_div]
  obtain ⟨D,hD⟩ := eventual_sum_le hz
  obtain ⟨B,hB,hb⟩ := reward_window h hp
  refine ⟨B * (1 + 2*C) + (1+1/(M:ℝ))*D,?_⟩
  intro K N hk
  apply (hb A hk).trans
  rw [← add_assoc]
  refine add_le_add (add_le_add_right
    (mul_le_mul_of_nonneg_left (add_le_add_right (endpoint_bound hC K) _) hB) _) ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sum_Ico_eq_sub _ hk]
  refine (sub_le_self _ (sum_nonneg fun s _ => div_nonneg
    (penalty_ge g (sumRep A s)) (den_pos _).le)).trans ?_
  simpa only [sum_const_zero,zero_add] using hD N

end Erdos749.Angular

namespace Erdos749

/-- Harmonic mass in the half-open interval [K,N). -/
def window (S : Set ℕ) (K N : ℕ) :=
  ∑ s ∈ Ico K N, hit S s / den s

lemma window_eq (S : Set ℕ) {K N : ℕ} (hk : K ≤ N) :
    window S K N = harmonic S N - harmonic S K := sum_Ico_eq_sub _ hk

lemma five_window_pay (A : Set ℕ) (K N : ℕ) :
    8 * window (A+A) K N ≤ ∑ s ∈ Ico K N, payment 2 (sumRep A s) / den s := by
  rw [window,Finset.mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (den_pos _).le
  by_cases hs : s ∈ A+A
  · rw [hit,ite_eq_left hs,mul_one]
    exact (show (8:ℝ) ≤ 4 * (↑(2:ℕ):ℝ) by norm_num).trans (payment_ge (sumRep_pos.mpr hs))
  · rw [hit,ite_eq_right hs,mul_zero]
    exact payment_nn _ _

lemma seven_window_pay (A : Set ℕ) (K N : ℕ) :
    12 * window (A+A) K N + 4 * window (level A 4) K N ≤
      ∑ s ∈ Ico K N, payment 3 (sumRep A s) / den s := by
  rw [window,window,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (den_pos _).le
  exact reward_three_at A s

/-- Cap five on an arbitrary window, allowing a finite exceptional prefix. -/
theorem five_windows {A : Set ℕ} (ha : ∀ᶠ n in atTop, sumRep A n ≤ 5)
    {p : ℝ} (hp : Angular.fiveBound < p) :
    ∃ B : ℝ, ∀ K N : ℕ, K ≤ N →
      window (A+A) K N ≤ p * (log (pt N) - log (pt K)) + B := by
  rw [← Angular.five_exact] at hp
  obtain ⟨B,hB⟩ := Angular.reward_eventual Angular.Five.limited ha hp
  refine ⟨B/8,?_⟩
  intro K N hk
  have hh := (five_window_pay A K N).trans (hB K N hk)
  unfold Angular.width at hh
  push_cast at hh
  linarith only [hh]

/-- The nonnegative fourfold-representation term is retained. -/
theorem seven_windows {A : Set ℕ} (ha : ∀ᶠ n in atTop, sumRep A n ≤ 7)
    {p : ℝ} (hp : Angular.sevenBound < p) :
    ∃ B : ℝ, ∀ K N : ℕ, K ≤ N →
      window (A+A) K N + window (level A 4) K N / 3 ≤
        p * (log (pt N) - log (pt K)) + B := by
  rw [← Angular.seven_exact] at hp
  obtain ⟨B,hB⟩ := Angular.reward_eventual Angular.Seven.limited ha hp
  refine ⟨B/12,?_⟩
  intro K N hk
  have hh := (seven_window_pay A K N).trans (hB K N hk)
  unfold Angular.width at hh
  push_cast at hh
  linarith only [hh]

end Erdos749
