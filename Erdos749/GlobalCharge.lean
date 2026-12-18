import Erdos749.Uniform
import Erdos749.Density

open Finset MeasureTheory Real Filter AdditiveCombinatorics
open scoped Pointwise Classical
noncomputable section
namespace Erdos749

/-!
Convert arbitrary finite-set estimates into uniform prefix bounds for
a single infinite set. The diagonal surcharge can be any fixed J ≥ 0.
-/

def R (A : Set ℕ) (N : ℕ) := ∑ s ∈ range N, (sumRep A s : ℝ) / den s
def Q (A : Set ℕ) (N : ℕ) := ∑ s ∈ range N, (sumRep A s : ℝ)^2 / den s
def E (A : Set ℕ) (N : ℕ) := ∑ s ∈ range N, exceptional A s / den s
def balance (A : Set ℕ) (b J : ℝ) (N : ℕ) :=
  b * R A N - Q A N + J * E A N

lemma Q_nn (A : Set ℕ) (N : ℕ) : 0 ≤ Q A N :=
  sum_nonneg fun s _ => div_nonneg (sq_nonneg _) (den_pos s).le

lemma energy_le_Q (A : Set ℕ) (N : ℕ) : energy (box A (N/2)) (N/2) ≤ Q A N := by
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (f := fun s => (sumRep A s : ℝ)^2 / den s)
    (range_mono (show 2*(N/2) ≤ N by omega)) (fun s _ _ =>
      div_nonneg (sq_nonneg _) (den_pos s).le))
  exact sum_le_sum fun s _ => div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (reps_nn _ _) (reps_le _ _ _) _) (den_pos s).le

lemma full_charge (A : Set ℕ) (N : ℕ) {η : ℝ} (he : 0 < η) :
    R A N ≤ firstMoment (box A (N/2)) (N/2) + η * Q A N + 2 / η := by
  let f := fun s => if s < N/2 then (sumRep A s : ℝ) / den s else 0
  have hh : ∑ s ∈ range N, f s ≤ firstMoment (box A (N/2)) (N/2) := by
    have h := sum_le_sum_of_subset_of_nonneg
      (f := fun s => reps (box A (N/2)) s / den s)
      (show (range N).filter (· < N/2) ⊆ range (2*(N/2)) by
        intro s hs
        have := (mem_filter.mp hs).2
        exact mem_range.mpr (by omega))
      (fun s _ _ => div_nonneg (reps_nn _ _) (den_pos s).le)
    rw [sum_filter] at h
    apply le_trans _ h
    refine sum_le_sum fun s _ => ?_
    unfold f
    split
    next hs => rw [reps_eq A hs]
    · exact le_rfl
  have hk : ∑ _ ∈ range N, 2 / ((pt N)*η) ≤ 2 / η := by
    rw [sum_const, card_range, nsmul_eq_mul]
    unfold pt
    field_simp
    linarith
  apply le_trans _ (add_le_add (add_le_add_left hh (η * Q A N)) hk)
  rw [Q, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  have hd := den_pos s
  have ht := pt_pos N
  by_cases hs : s < N/2
  · rw [show f s = (sumRep A s : ℝ) / den s by exact ite_eq_left hs]
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · rw [show f s = 0 by exact ite_eq_right hs, zero_add]
    have hn : pt N ≤ 2 * den s := by
      have h' : (N:ℝ) ≤ 2*(s:ℝ)+1 := by exact_mod_cast (show N ≤ 2*s+1 by omega)
      unfold pt den
      linarith
    have h₁ : 1 / (den s * η) ≤ 2 / (pt N * η) := by
      field_simp
      linarith
    apply le_trans _ (add_le_add_right h₁ _)
    field_simp
    nlinarith [sq_nonneg (η * (sumRep A s:ℝ) - 1)]

lemma weighted_box (F : Finset ℕ) {N : ℕ} (hF : F ⊆ range N) :
    (∑ a ∈ F, 1 / den (a+a))^2 ≤ firstMoment F N := by
  rw [sq, Finset.sum_mul_sum, ← sum_product' (f := fun a b => 1 / den (a+a) * (1 / den (b+b)))]
  have he : firstMoment F N = ∑ p ∈ pairs F, 1 / den (total p) := by
    rw [sum_reps hF (fun k => 1 / den k), firstMoment]
    exact sum_congr rfl fun s _ => by ring
  rw [he]
  refine sum_le_sum fun p _ => ?_
  have h₁ := den_pos (p.1+p.1)
  have h₂ := den_pos (p.2+p.2)
  have h₃ := den_pos (total p)
  field_simp
  unfold den total
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2]

lemma diagonal_charge (A : Set ℕ) (N : ℕ) {η : ℝ} (he : 0 < η) :
    E A N ≤ η * Q A N + 1/η + 1 := by
  let F := box A (N/2)
  let D := fun a : ℕ => a+a
  let S := insert (N/2) F
  have inj : Set.InjOn D ↑S := by intro a _ b _ h; unfold D at h; omega
  have hh : (range N).filter (fun s => ∃ a ∈ A, a+a = s) ⊆ S.image D := by
    intro s hs
    obtain ⟨h, a, ha, rfl⟩ := mem_filter.mp hs
    have := mem_range.mp h
    refine mem_image.mpr ⟨a, mem_insert.mpr ?_, rfl⟩
    by_cases h' : a = N/2
    · exact Or.inl h'
    · exact Or.inr (mem_box.mpr ⟨by omega,ha⟩)
  have h := sum_le_sum_of_subset_of_nonneg (f := fun s => 1 / den s) hh
    (fun s _ _ => (one_div_pos.mpr (den_pos s)).le)
  rw [sum_image inj, sum_filter, show S = insert (N/2) F by rfl, sum_insert (by simp [F])] at h
  have hw := (weighted_box F (box_range _ _)).trans
    ((firstMoment_energy _ _).trans (energy_le_Q A N))
  have hl := endpoint_Young (d := 1) (r := ∑ a ∈ F, 1 / den (a+a)) (w := 1) one_pos he
  have hd : 1 / den (N/2+N/2) ≤ 1 := (div_le_iff₀ (den_pos _)).mpr (by simpa using den_ge _)
  simp only [E, exceptional, ite_div, zero_div, D] at h ⊢
  linarith only [h, hd, hl, mul_le_mul_of_nonneg_left hw he.le]

lemma E_le_log (A : Set ℕ) (N : ℕ) : E A N ≤ log (pt N) := by
  apply le_trans _ (harmonic_le N)
  refine sum_le_sum fun s _ => div_le_div_of_nonneg_right ?_ (den_pos _).le
  unfold exceptional
  split <;> norm_num

lemma budget (A : Set ℕ) (N : ℕ) (b : ℝ) :
    2*b * R A N ≤ Q A N + b^2 * log (pt N) := by
  apply le_trans _ (add_le_add_right
    (mul_le_mul_of_nonneg_left (harmonic_le N) (sq_nonneg b)) _)
  rw [R, Q, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  have := den_pos s
  field_simp
  nlinarith [sq_nonneg ((sumRep A s:ℝ) - b)]

def globalLoss (b J : ℝ) (L : ℕ) := uniformLoss b L + b*(2/u L) + J*(1/u L + 1)

lemma cap_free_bound (A : Set ℕ) (N : ℕ) {L : ℕ} {b J : ℝ}
    (hL : 4 ≤ L) (hb : 4 ≤ b) (hJ : 0 ≤ J) :
    balance A b J N ≤ price b * log (pt N) + (5*b+J)*u L*Q A N + globalLoss b J L := by
  have h₀ : 0 ≤ b := by linarith
  have hu := u_pos (show 0 < L by omega)
  have h₁ := uniform_logarithmic (box_range A (N/2)) hL hb
  have h₂ := mul_le_mul_of_nonneg_left (full_charge A N hu) h₀
  have h₃ := mul_le_mul_of_nonneg_left (diagonal_charge A N hu) hJ
  have h₄ := mul_le_mul_of_nonneg_left (energy_le_Q A N) (show 0 ≤ 4*b*u L by positivity)
  have hp : log (pt (N/2)) ≤ log (pt N) := log_le_log (pt_pos _) (by
    unfold pt
    gcongr
    exact Nat.div_le_self _ _)
  have hl := mul_le_mul_of_nonneg_left hp (show 0 ≤ price b by unfold price; positivity)
  unfold balance globalLoss
  linarith only [h₁, h₂, h₃, h₄, hl, energy_le_Q A N]

def coeffLoss (b J : ℝ) := (5*b+J)*(b^2+2*J)

lemma globalLoss_nn {b J : ℝ} (hb : 4 ≤ b) (hJ : 0 ≤ J) (L : ℕ) :
    0 ≤ globalLoss b J L := by
  have := localLoss_nn hb L (L^2)
  have := shiftLoss_nn (L^2)
  have hh : 0 ≤ u L := by unfold u; positivity
  unfold globalLoss uniformLoss truncLoss
  positivity

theorem finite_balance (A : Set ℕ) (N : ℕ) {L : ℕ} {b J : ℝ}
    (hL : 4 ≤ L) (hb : 4 ≤ b) (hJ : 0 ≤ J) :
    balance A b J N ≤ (price b + coeffLoss b J * u L) * log (pt N) + globalLoss b J L := by
  have hu := u_pos (show 0 < L by omega)
  by_cases he : 0 ≤ balance A b J N
  · have hh : Q A N ≤ (b^2+2*J) * log (pt N) := by
      unfold balance at he
      linarith only [he, budget A N b, mul_le_mul_of_nonneg_left (E_le_log A N) hJ]
    have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ (5*b+J)*u L by positivity)
    unfold coeffLoss
    linarith only [cap_free_bound A N hL hb hJ, hm]
  · have hn := log_nonneg (pt_ge N)
    have hg := globalLoss_nn hb hJ L
    exact (not_le.mp he).le.trans (by unfold price coeffLoss; positivity)

/-- A single cutoff works simultaneously for every set of natural numbers. -/
theorem uniform_balance {b J p : ℝ} (hb : 4 ≤ b) (hJ : 0 ≤ J) (hp : price b < p) :
    ∀ᶠ N in atTop, ∀ A : Set ℕ, balance A b J N ≤ p * log (pt N) := by
  obtain ⟨L, hL⟩ := exists_nat_gt (max 4 (coeffLoss b J / (p-price b)))
  have hL' : 4 ≤ L := by exact_mod_cast ((le_max_left _ _).trans hL.le : (4:ℝ) ≤ L)
  let a := price b + coeffLoss b J * u L
  have ha : 0 < p - a := by
    have hh := (div_lt_iff₀ (sub_pos.mpr hp)).mp ((le_max_right _ _).trans_lt hL)
    have hl : coeffLoss b J / (L:ℝ) < p-price b := (div_lt_iff₀ (by positivity)).mpr
      (by linarith)
    unfold a u
    rw [← mul_div_assoc, mul_one]
    linarith
  filter_upwards [log_tendsto.eventually_gt_atTop (globalLoss b J L/(p-a))] with N hn A
  have ht := (div_lt_iff₀ ha).mp hn
  have he : balance A b J N ≤ a * log (pt N) + globalLoss b J L := finite_balance A N hL' hb hJ
  linarith only [ht, he]

theorem balance_logUpper (A : Set ℕ) {b J : ℝ} (hb : 4 ≤ b) (hJ : 0 ≤ J) :
    LogUpper (balance A b J) (price b) :=
  fun _ hp => (uniform_balance hb hJ hp).mono fun _ h => h A

end Erdos749
