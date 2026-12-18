import Erdos749.GlobalCharge

open Finset MeasureTheory Real Filter AdditiveCombinatorics
open scoped Pointwise Classical
noncomputable section
namespace Erdos749

/-!
A uniform holes-versus-large-multiplicities inequality, with *no*
assumption at all on the set, its size or its representation function.
-/

def penalty (g k : ℕ) : ℝ :=
  if 2*g+2 ≤ k then ((k:ℝ)-2)*(k-2*(g:ℝ)) else 0

def logPenalty (A : Set ℕ) (g N : ℕ) :=
  ∑ s ∈ range N, penalty g (sumRep A s) / den s

lemma penalty_ge (g k : ℕ) : 0 ≤ penalty g k := by
  unfold penalty
  split
  next h =>
    have : 2*(g:ℝ)+2 ≤ k := by exact_mod_cast h
    exact mul_nonneg (by linarith [(Nat.cast_nonneg (α := ℝ) g)]) (by linarith)
  · exact le_rfl

lemma pointwise_balance (A : Set ℕ) (g s : ℕ) :
    payment g (sumRep A s) - penalty g (sumRep A s) ≤
    charge (beta g) (sumRep A s) + 4*(g:ℝ) * exceptional A s := by
  by_cases hk : 2*g+2 ≤ sumRep A s
  · have h : 2*(g:ℝ)+2 ≤ sumRep A s := by exact_mod_cast hk
    have hc : charge (beta g) (sumRep A s) ≤ 4*(g:ℝ) := by
      unfold charge beta
      nlinarith [(Nat.cast_nonneg (α := ℝ) (sumRep A s)), (Nat.cast_nonneg (α := ℝ) g)]
    rw [payment, ite_eq_right (by omega), max_eq_left hc, penalty, ite_eq_left hk]
    apply le_trans _ (le_add_of_nonneg_right
      (mul_nonneg (by positivity : 0 ≤ 4*(g:ℝ)) (exceptional_nn A s)))
    unfold charge beta
    exact le_of_eq (by ring)
  · rw [penalty, ite_eq_right hk, sub_zero]
    exact payment_good (by omega)

theorem reward_balance (A : Set ℕ) (g N : ℕ) :
    logPayment A g N - logPenalty A g N ≤ balance A (beta g) (4*g) N := by
  rw [logPayment, logPenalty, balance, R, Q, E, Finset.mul_sum, Finset.mul_sum,
    ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [← sub_div, ← mul_div_assoc, ← sub_div, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (pointwise_balance A g s) (den_pos _).le

/-- At every sufficiently large cutoff this holds simultaneously for
all sets of natural numbers, even sets chosen after seeing the cutoff. -/
theorem uniform_tradeoff {g : ℕ} (hg : 1 ≤ g) {p : ℝ} (hp : price (beta g) < p) :
    ∀ᶠ N in atTop, ∀ A : Set ℕ, logPayment A g N - logPenalty A g N ≤ p * log (pt N) := by
  filter_upwards [uniform_balance (beta_ge hg) (show 0 ≤ 4*(g:ℝ) by positivity) hp] with N h A
  exact (reward_balance A g N).trans (h A)

def level (A : Set ℕ) (k : ℕ) : Set ℕ := {n | sumRep A n = k}
def high (A : Set ℕ) (k : ℕ) : Set ℕ := {n | k ≤ sumRep A n}

lemma reward_three_at (A : Set ℕ) (s : ℕ) :
    12 * hit (A+A) s + 4 * hit (level A 4) s ≤ payment 3 (sumRep A s) := by
  by_cases h : s ∈ level A 4
  · have hk : sumRep A s = 4 := h
    have hm : s ∈ A+A := sumRep_pos.mp (by omega)
    rw [hit, hit, ite_eq_left h, ite_eq_left hm, hk]
    norm_num [payment, charge, beta]
  · rw [show hit (level A 4) s = 0 by exact ite_eq_right h, mul_zero, add_zero]
    by_cases hm : s ∈ A+A
    · rw [hit, ite_eq_left hm, mul_one]
      have hu := payment_ge (g := 3) (sumRep_pos.mpr hm)
      push_cast at hu
      linarith
    · rw [hit, ite_eq_right hm, mul_zero]
      exact payment_nn _ _

lemma reward_three (A : Set ℕ) (N : ℕ) :
    12 * harmonic (A+A) N + 4 * harmonic (level A 4) N ≤ logPayment A 3 N := by
  rw [harmonic, harmonic, logPayment, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (den_pos _).le
  exact reward_three_at A s

def deficit : ℝ := 323279 / 6350400

lemma price_three : price (beta 3) = 12 - deficit := by
  norm_num [price, beta, gain, deficit]

theorem uniform_seven {η : ℝ} (he : 0 < η) :
    ∀ᶠ N in atTop, ∀ A : Set ℕ,
    12 * harmonic (A+A) N + 4 * harmonic (level A 4) N ≤
      (12 - deficit + η) * log (pt N) + logPenalty A 3 N := by
  filter_upwards [uniform_tradeoff (g := 3) (by norm_num)
    (show price (beta 3) < 12 - deficit + η by rw [price_three]; linarith)] with N h A
  linarith only [h A, reward_three A N]

lemma complement_harmonic (S : Set ℕ) (N : ℕ) :
    harmonic S N + harmonic Sᶜ N = ∑ n ∈ range N, 1 / den n := by
  rw [harmonic, harmonic, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : s ∈ S <;> simp [hit, hs]

/-- At negligible logarithmic cost, every missed sum earns 12, every
fourfold sum costs 4 and each k ≥ 8 earns (k−2)(k−6). The net credit
is bounded below by a strictly positive constant times log N. -/
theorem uniform_hole_tail {η : ℝ} (he : 0 < η) :
    ∀ᶠ N in atTop, ∀ A : Set ℕ,
    (323279/6350400 - η) * log (pt N) + 4 * harmonic (level A 4) N ≤
      12 * harmonic (A+A)ᶜ N + logPenalty A 3 N := by
  filter_upwards [uniform_seven (half_pos he), log_tendsto.eventually_gt_atTop (24/η)] with N h hl A
  have hh := h A
  unfold deficit at hh
  linarith only [hh, complement_harmonic (A+A) N, harmonic_ge N, (div_lt_iff₀ he).mp hl]

/-- Any slope below the lower natural density eventually holds on
logarithmic prefixes; no existence of the natural density is needed. -/
theorem harmonic_from_lower (S : Set ℕ) {η : ℝ} (he : 0 < η) :
    ∀ᶠ N in atTop, (S.lowerDensity - η) * log (pt N) ≤ harmonic S N := by
  by_cases hd : S.lowerDensity - η/2 < 0
  · exact Eventually.of_forall fun N => (mul_nonpos_of_nonpos_of_nonneg
      (by linarith : S.lowerDensity - η ≤ 0) (log_nonneg (pt_ge N))).trans (harmonic_nn S N)
  obtain ⟨B,hB⟩ := harmonic_lower (S := S) (d := S.lowerDensity - η/2) (by linarith)
    (not_lt.mp hd)
  filter_upwards [log_tendsto.eventually_gt_atTop (2*B/η)] with N h
  linarith only [hB N, (div_lt_iff₀ he).mp h]

theorem harmonic_from_upper (S : Set ℕ) {η : ℝ} (he : 0 < η) :
    ∀ᶠ N in atTop, harmonic S N ≤ (S.upperDensity + η) * log (pt N) := by
  let d := S.upperDensity + η/2
  have hn : ∀ᶠ n in atTop, S.partialDensity Set.univ n ≤ 1 := by
    filter_upwards [eventually_gt_atTop 0] with n hp
    rw [partial_eq, div_le_iff₀ (by positivity : 0 < (n:ℝ)), one_mul]
    exact preCount_le S n
  have ht := eventually_lt_of_limsup_lt (show S.upperDensity < d by unfold d; linarith)
    (isBoundedUnder_of_eventually_le hn)
  obtain ⟨T,hT⟩ := eventually_atTop.1 (ht.and (eventually_gt_atTop 0))
  have hd (n : ℕ) (h : T ≤ n) : preCount S n ≤ d*n := by
    obtain ⟨hs,hp⟩ := hT n h
    rw [partial_eq] at hs
    exact ((div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mp hs).le
  have hd' : 0 ≤ d := by
    have := (preCount_nn S T).trans (hd T le_rfl)
    exact nonneg_of_mul_nonneg_left this (by exact_mod_cast (hT T le_rfl).2)
  let f := fun i => d - hit S i
  have hb (n : ℕ) : 0 ≤ (∑ i ∈ range n, f i) + (T:ℝ) := by
    simp only [f, sum_sub_distrib, sum_hit, sum_const, card_range, nsmul_eq_mul]
    by_cases h : T ≤ n
    · linarith [hd n h, (Nat.cast_nonneg (α := ℝ) T)]
    · have h' : (n:ℝ) ≤ T := by exact_mod_cast (not_le.mp h).le
      linarith [show 0 ≤ n*d by positivity, preCount_le S n]
  filter_upwards [log_tendsto.eventually_gt_atTop (T/η)] with N h
  have ha := abel f T hb N
  have hx := div_nonneg (hb N) (den_pos N).le
  have hy : ∑ i ∈ range N, f i / den i =
      d * (∑ i ∈ range N, 1 / den i) - harmonic S N := by
    rw [harmonic, Finset.mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    unfold f
    ring
  rw [hy] at ha
  have hh := mul_le_mul_of_nonneg_left (harmonic_le N) hd'
  unfold d at ha hh
  linarith only [hx, ha, hh, (div_lt_iff₀ he).mp h]

def tailSlope (A : Set ℕ) :=
  deficit - 12 * (1 - (A+A).lowerDensity) + 4 * (level A 4).lowerDensity

/-- An unconditional lower logarithmic mean for the weighted tail above seven. -/
theorem weighted_tail (A : Set ℕ) {η : ℝ} (he : 0 < η) :
    ∀ᶠ N in atTop, (tailSlope A - η) * log (pt N) ≤ logPenalty A 3 N := by
  have h : 0 < η/17 := by positivity
  filter_upwards [uniform_seven h, harmonic_from_lower (A+A) h,
    harmonic_from_lower (level A 4) h] with n h₁ h₂ h₃
  unfold tailSlope
  linarith only [h₁ A, h₂, h₃]

theorem eventual_sum_le {f g : ℕ → ℝ} (h : ∀ᶠ n in atTop, f n ≤ g n) :
    ∃ B : ℝ, ∀ N, (∑ n ∈ range N, f n) ≤ (∑ n ∈ range N, g n) + B := by
  obtain ⟨T, ht⟩ := eventually_atTop.1 h
  let e := fun n => max (f n - g n) 0
  refine ⟨∑ n ∈ range T, e n, fun N => ?_⟩
  have hh := sum_le_sum_of_subset_of_nonneg (f := e)
    (show (range N).filter (· < T) ⊆ range T from
      fun _ hs => mem_range.mpr (mem_filter.mp hs).2) (fun _ _ _ => le_max_right _ _)
  apply le_trans _ (add_le_add_right hh _)
  rw [sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  split
  · exact (sub_le_iff_le_add'.mp (le_max_left (f n - g n) 0))
  next hn => simpa using ht n (not_lt.mp hn)

lemma penalty_at {A : Set ℕ} {C : ℝ} (hC : 8 ≤ C) {s : ℕ} (hs : (sumRep A s:ℝ) ≤ C) :
    penalty 3 (sumRep A s) ≤ (C-2)*(C-6) * hit (high A 8) s := by
  unfold penalty hit high
  simp only [Set.mem_ofPred_eq, show 2*3+2 = 8 by rfl]
  split
  next ht =>
    have : (8:ℝ) ≤ sumRep A s := by exact_mod_cast ht
    push_cast
    rw [mul_one, show (2:ℝ)*3 = 6 by norm_num]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  · simp

lemma penalty_eventually {A : Set ℕ} {C : ℝ} (hC : 8 ≤ C)
    (h : ∀ᶠ s in atTop, (sumRep A s:ℝ) ≤ C) :
    ∃ B : ℝ, ∀ N, logPenalty A 3 N ≤ (C-2)*(C-6) * harmonic (high A 8) N + B := by
  have hh : ∀ᶠ s in atTop, penalty 3 (sumRep A s) / den s ≤
      (C-2)*(C-6) * (hit (high A 8) s / den s) := by
    filter_upwards [h] with s hs
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (den_pos _).le
    exact penalty_at hC hs
  simpa only [logPenalty, harmonic, Finset.mul_sum] using eventual_sum_le hh

lemma penalty_logUpper {A : Set ℕ} {C : ℝ} (hC : 8 ≤ C)
    (h : ∀ᶠ n in atTop, (sumRep A n:ℝ) ≤ C) :
    LogUpper (logPenalty A 3) ((C-2)*(C-6) * (high A 8).upperDensity) := by
  let K := (C-2)*(C-6)
  have hk : 0 < K := mul_pos (by linarith) (by linarith)
  obtain ⟨B,hB⟩ := penalty_eventually hC h
  intro b hb
  let d := (b - K * (high A 8).upperDensity)/2
  have hd : 0 < d := half_pos (sub_pos.mpr hb)
  obtain hh := harmonic_from_upper (high A 8) (div_pos hd hk)
  filter_upwards [hh, log_tendsto.eventually_gt_atTop (B/d)] with N h₁ h₂
  have hw := mul_le_mul_of_nonneg_left h₁ hk.le
  have ht : K * (((high A 8).upperDensity + d/K) * log (pt N)) =
      (K * (high A 8).upperDensity + d) * log (pt N) := by field_simp
  rw [ht] at hw
  have hu := (div_lt_iff₀ hd).mp h₂
  change logPenalty A 3 N ≤ _
  have hv : logPenalty A 3 N ≤ K * harmonic (high A 8) N + B := hB N
  unfold d at hw hu
  linarith only [hw, hu, hv]

/-- Under any eventual cap C ≥ 8, enough of the numbers must have
at least eight ordered representations. -/
theorem high_density_tradeoff {A : Set ℕ} {C : ℝ} (hC : 8 ≤ C)
    (h : ∀ᶠ n in atTop, (sumRep A n:ℝ) ≤ C) :
    tailSlope A ≤ (C-2)*(C-6) * (high A 8).upperDensity := by
  let K := (C-2)*(C-6)
  have he := penalty_logUpper hC h
  by_contra! h'
  let a := K * (high A 8).upperDensity
  let d := (tailSlope A - a)/3
  have hd : 0 < d := div_pos (sub_pos.mpr h') (by norm_num)
  obtain ⟨N,hn,ht,hl⟩ := ((he (a+d) (lt_add_of_pos_right _ hd)).and
    ((weighted_tail A hd).and (log_tendsto.eventually_gt_atTop 0))).exists
  have hx : a + d < tailSlope A - d := by unfold d at *; linarith
  exact (mul_lt_mul_of_pos_right hx hl).not_ge (ht.trans hn)

end Erdos749
