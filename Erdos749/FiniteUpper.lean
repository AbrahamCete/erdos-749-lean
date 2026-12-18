import Erdos749.Quadratic

open Finset MeasureTheory Real Filter
open scoped Classical
noncomputable section
namespace Erdos749.Angular

/-!
Upper estimate before bounding individual representation fibers. The
constants in O_L(1) are independent of N and of the finite set F.
-/

def pivot (d : Data) : ℝ := √((d.b : ℝ)/d.a)

def rate (d : Data) : ℝ := d.weight + 2*(d.a:ℝ)*d.b

def lossRate (d : Data) := rate d + fineCoeff d (pivot d)

variable {d : Data} {g N H L K : ℕ} {F : Finset ℕ}

lemma rate_nn (h : d.Valid g) : 0 ≤ rate d := by
  have ha : 0 < (d.a : ℝ) := by exact_mod_cast h.ap
  have hb : 0 < (d.b : ℝ) := by exact_mod_cast h.bp
  rw [rate,weight_eq]
  exact add_nonneg (agg_nonneg _ _ fun _ => sq_nonneg _) (by positivity)

lemma lossRate_nn (h : d.Valid g) : 0 ≤ lossRate d :=
  add_nonneg (rate_nn h) (fineCoeff_nn _ _)

lemma combine (h : d.Valid g) (hF : F ⊆ range N) (hf : Above F K)
    (hK : K ≤ N) {η : ℝ} (he : 0 < η) :
    rate d * firstMoment F N ≤
      fine d F + (d.a:ℝ)^2 * main4 F N K + (d.b:ℝ)^2 * width K N +
      lossRate d * boundaryLoss F N η := by
  have ha : 0 < (d.a : ℝ) := by exact_mod_cast h.ap
  have hb : 0 < (d.b : ℝ) := by exact_mod_cast h.bp
  have ht : (d.a:ℝ) * pivot d ^ 2 = d.b := by
    rw [pivot, sq_sqrt (by positivity)]; field_simp
  have hm := fourth_tangent (r := pivot d) ha (sqrt_nonneg _) ht F N K hK
  have hp : (d.weight:ℝ) ≤ (d.a:ℝ)*d.b := by exact_mod_cast h.price
  have hu := mul_le_mul_of_nonneg_right hp (variance_nn F N K hK (pivot d))
  have hr : firstMoment F N ≤ main2 F N K + boundaryLoss F N η := localized_second hF hf he
  have hr' := mul_le_mul_of_nonneg_left hr (rate_nn h)
  unfold lossRate rate at *
  linarith only [hr',hm,hu,fine_tangent hF he hK d (pivot d)]

lemma fine_nn (d : Data) (F : Finset ℕ) : 0 ≤ fine d F :=
  agg_nonneg _ _ fun _ => integral_nonneg fun _ => sq_nonneg _

lemma bd_nn (F : Finset ℕ) (N : ℕ) {η : ℝ} (he : 0 < η) : 0 ≤ boundaryLoss F N η := by
  unfold boundaryLoss
  have := energy_nn F N
  positivity

lemma before_combine (h : d.Valid g) (hF : F ⊆ range N) (hf : Above F K)
    (hK : K ≤ N) (hL : 4 ≤ L)
    (hH : H = L^2) :
    (1-u L) * (rate d * firstMoment F N - fine d F) ≤
      (d.a:ℝ)^2 * blended F N H + (d.b:ℝ)^2 * width K N +
      lossRate d * boundaryLoss F N (u L) + (d.a:ℝ)^2 * fourthLoss L H := by
  have hu := u_pos (show 0 < L by omega)
  have hc := mul_le_mul_of_nonneg_left (combine h hF hf hK hu)
    (show 0 ≤ 1 - u L by linarith [u_le hL])
  have hi (a b : ℝ) : IntervalIntegrable (fun t => t * G F t ^ 4) volume a b :=
    (continuous_id.mul ((G_cont F).pow _)).intervalIntegrable _ _
  have hx : main4 F N K ≤ ∫ t in cut N..1, t * G F t ^ 4 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi (cut N) (cut K)) (hi (cut K) 1)]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg (cut_le K) fun t ht =>
      mul_nonneg ((cut_pos K).le.trans ht.1) (by positivity))
  have hm : (1-u L)*main4 F N K ≤ blended F N H + fourthLoss L H :=
    (mul_le_mul_of_nonneg_left hx (by linarith [u_le hL] : 0 ≤ 1 - u L)).trans
      (uniform_fourth hF (by rw [hH]; positivity) hL)
  linarith only [hc, mul_le_mul_of_nonneg_left hm (sq_nonneg (d.a:ℝ)),
    mul_nonneg hu.le (mul_nonneg (sq_nonneg (d.b:ℝ)) (width_nn hK)),
    mul_nonneg hu.le (mul_nonneg (lossRate_nn h) (bd_nn F N hu))]

lemma line_bound (l : P) :
    ∃ B ≥ (0:ℝ), ∀ {F : Finset ℕ} {N : ℕ}, F ⊆ range N → line F l ≤ B * energy F N := by
  obtain ⟨x,_,hx⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_isMaxOn
    (Set.nonempty_Icc.mpr zero_le_one) (val_cont l).continuousOn
  let B := max (val l x) 0
  have hb : 0 ≤ B := le_max_right _ _
  refine ⟨B,hb,?_⟩
  intro F N hF
  have h : line F l ≤ B * ∑ p ∈ pairs F, 1 / den (total p) := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun p _ => ?_
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right
      ((hx (Set.Ico_subset_Icc_self (location_mem p))).trans (le_max_left _ _)) (den_pos _).le
  rw [sum_reps hF (fun s => 1/den s)] at h
  simp only [← mul_div_assoc, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (firstMoment_energy F N) hb)

theorem finite_upper_on (h : d.Valid g) :
    ∃ B ≥ (0:ℝ), ∀ L : ℕ, 4 ≤ L → ∃ C : ℝ,
      ∀ {F : Finset ℕ} {K N : ℕ}, F ⊆ range N → Above F K → K ≤ N →
      line F d.credit - full d F ≤ (d.cost:ℝ) * width K (2*N+L^2) +
        B * u L * energy F N + C := by
  obtain ⟨B,hB,hline⟩ := line_bound d.credit
  refine ⟨B + 2 * lossRate d + rate d,add_nonneg (add_nonneg hB (mul_nonneg (by norm_num) (lossRate_nn h))) (rate_nn h),?_⟩
  intro L hL
  obtain ⟨C,hC⟩ := envelope h hL (H := L^2) rfl
  refine ⟨C + lossRate d * (2+14/u L) + (d.a:ℝ)^2*fourthLoss L (L^2),?_⟩
  intro F K N hF hf hK
  have hh := before_combine h hF hf hK hL (H := L^2) rfl
  have hp := mul_le_mul_of_nonneg_left (hline hF) (u_pos (show 0 < L by omega)).le
  have hl := width_mono K (show N ≤ 2*N+L^2 by omega)
  rw [cost_eq]
  rw [credit_line hF] at hp ⊢
  let y := rate d * firstMoment F N - fine d F
  let z := (d.b:ℝ)^2 * width K N + lossRate d * boundaryLoss F N (u L) +
    (d.a:ℝ)^2 * fourthLoss L (L^2)
  have hu := u_pos (show 0 < L by omega)
  have h1 : 0 ≤ 1 - u L := by linarith [u_le hL]
  have hz : 0 ≤ z := add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (width_nn hK))
    (mul_nonneg (lossRate_nn h) (bd_nn F N hu)))
    (mul_nonneg (sq_nonneg _) (by unfold fourthLoss; positivity))
  have hy : (1-u L) * y ≤ rate d * energy F N := by
    have hi := mul_le_mul_of_nonneg_left (firstMoment_energy F N) (rate_nn h)
    unfold y
    linarith only [mul_nonneg hu.le (mul_nonneg (rate_nn h) (energy_nn F N)),
      mul_le_mul_of_nonneg_left hi h1, mul_nonneg h1 (fine_nn d F)]
  have he : (1-u L)*y ≤ (1-u L)*(d.a:ℝ)^2*blended F N (L^2) + z +
      u L * rate d * energy F N := by
    unfold y z at *
    linarith only [mul_le_mul_of_nonneg_left hh h1, mul_nonneg hu.le hz,
      mul_le_mul_of_nonneg_left hy hu.le]
  unfold y z rate boundaryLoss at he
  unfold rate
  linarith only [hp,he,hC hF hf hK,mul_le_mul_of_nonneg_left hl (sq_nonneg (d.b:ℝ))]

end Erdos749.Angular
