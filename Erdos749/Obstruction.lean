import Erdos749.Tradeoff

open Finset MeasureTheory Real Filter AdditiveCombinatorics
open scoped Pointwise Classical
noncomputable section
namespace Erdos749

/-!
Main logarithmic and lower-density obstructions. All multiplicities
are ordered and an arbitrary finite collection of exceptions is allowed.
-/

theorem payment_logUpper {A : Set ℕ} {g : ℕ} (hg : 1 ≤ g)
    (h : ∀ᶠ n in atTop, sumRep A n ≤ 2*g+1) :
    LogUpper (logPayment A g) (price (beta g)) := by
  have hz : ∀ᶠ n in atTop, penalty g (sumRep A n) / den n ≤ (0:ℝ) := by
    filter_upwards [h] with n hn
    rw [penalty, ite_eq_right (by omega), zero_div]
  obtain ⟨B,hB⟩ := eventual_sum_le hz
  intro b hb
  obtain ⟨p,hp,hp'⟩ := exists_between hb
  filter_upwards [uniform_tradeoff hg hp,
    log_tendsto.eventually_gt_atTop (B/(b-p))] with N ht hl
  have he : logPenalty A g N ≤ B := by simpa [logPenalty] using hB N
  linarith only [ht A, he, (div_lt_iff₀ (sub_pos.mpr hp')).mp hl]

theorem payment_limsup {A : Set ℕ} {g : ℕ} (hg : 1 ≤ g)
    (h : ∀ᶠ n in atTop, sumRep A n ≤ 2*g+1) :
    atTop.limsup (fun N => logPayment A g N / log (pt N)) ≤ price (beta g) :=
  (payment_logUpper hg h).limsup fun _ =>
    sum_nonneg fun s _ => div_nonneg (payment_nn _ _) (den_pos s).le

lemma logPayment_dominates (A : Set ℕ) (g N : ℕ) :
    4*(g:ℝ) * harmonic (A+A) N ≤ logPayment A g N := by
  rw [harmonic, Finset.mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (den_pos _).le
  by_cases hs : s ∈ A+A
  · rw [hit, ite_eq_left hs, mul_one]
    exact payment_ge (sumRep_pos.mpr hs)
  · rw [hit, ite_eq_right hs, mul_zero]
    exact payment_nn _ _

def ceiling (g : ℕ) := price (beta g) / (4*g)

theorem sumset_logUpper {A : Set ℕ} {g : ℕ} (hg : 1 ≤ g)
    (h : ∀ᶠ n in atTop, sumRep A n ≤ 2*g+1) :
    LogUpper (harmonic (A+A)) (ceiling g) := by
  intro b hb
  have hp : 0 < 4*(g:ℝ) := by positivity
  have hb' := (div_lt_iff₀ hp).mp hb
  filter_upwards [payment_logUpper hg h _ hb'] with N hn
  apply le_of_mul_le_mul_left _ hp
  linarith only [logPayment_dominates A g N, hn]

theorem ordered_cap {A : Set ℕ} {g : ℕ} (hg : 1 ≤ g)
    (h : ∀ᶠ n in atTop, sumRep A n ≤ 2*g+1) :
    (A+A).lowerDensity ≤ ceiling g ∧ upperLogDensity (A+A) ≤ ceiling g := by
  have ht := sumset_logUpper hg h
  exact ⟨ht.density (by unfold ceiling price; positivity), ht.limsup (harmonic_nn _)⟩

/-- Eventual ordered cap five implies a logarithmic upper bound below 25/32. -/
theorem cap_five {A : Set ℕ} (h : ∀ᶠ n in atTop, sumRep A n ≤ 5) :
    (A+A).lowerDensity ≤ 38328481/50803200 ∧
    upperLogDensity (A+A) ≤ 38328481/50803200 := by
  rw [show (38328481:ℝ)/50803200 = ceiling 2 by norm_num [ceiling, price, beta, gain]]
  exact ordered_cap (by norm_num) h

/-- Eventual ordered cap seven rules out lower density one, unconditionally. -/
theorem cap_seven {A : Set ℕ} (h : ∀ᶠ n in atTop, sumRep A n ≤ 7) :
    (A+A).lowerDensity ≤ 75881521/76204800 ∧
    upperLogDensity (A+A) ≤ 75881521/76204800 := by
  rw [show (75881521:ℝ)/76204800 = ceiling 3 by norm_num [ceiling, price, beta, gain]]
  exact ordered_cap (by norm_num) h

theorem frequently_eight {A : Set ℕ}
    (h : 75881521/76204800 < (A+A).lowerDensity) :
    ∃ᶠ n in atTop, 8 ≤ sumRep A n := by
  intro hn
  exact h.not_ge (cap_seven (A := A) (hn.mono fun _ hi => by omega)).1

/-- A near-full witness for the target cannot have eventual cap seven. -/
theorem witness_obstruction {A : Set ℕ} {ε : ℝ} (he : ε < 323279/76204800)
    (h : 1 - ε ≤ (A+A).lowerDensity) :
    ∃ᶠ n in atTop, 8 ≤ sumRep A n :=
  frequently_eight (by linarith)

end Erdos749
