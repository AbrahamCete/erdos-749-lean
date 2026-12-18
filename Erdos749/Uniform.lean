import Erdos749.Remainder

open Finset MeasureTheory Real Filter AdditiveCombinatorics
open scoped Pointwise Classical
noncomputable section
namespace Erdos749

/-!
Removing all growth assumptions. At large t, the absolute estimate
G ≤ 1/t is enough. At small t, the shift perturbs the fourth integral
by at most a small relative error.
-/

def fourthLoss (L H : ℕ) := (2 * (H:ℝ) * (L:ℝ)) ^ 3

lemma uniform_mean {F : Finset ℕ} {N H L : ℕ} {t : ℝ} (hF : F ⊆ range N)
    (hp : 0 < H) (hL : 4 ≤ L) (ht : 0 < t) :
    (1-u L) * (t * G F t ^ 4) ≤
      (∑ s ∈ range (2*N+H), meanReps F H s ^ 2 * exp (-(den s*t))) + fourthLoss L H := by
  by_cases hh : 2 * (H:ℝ) * t ≤ u L
  · have hi := pow_le_pow_left₀ (by positivity) (mean_lower hF hp ht) 2
    have hm := (mul_le_mul_of_nonneg_left hi ht.le).trans (cs_laplace ht _ _)
    rw [mul_pow, ← pow_mul, sq (exp _), ← exp_add] at hm
    have hx : 1 - u L ≤ exp (-((H:ℝ)*t) + -((H:ℝ)*t)) :=
      le_trans (by linarith only [hh]) (add_one_le_exp _)
    have he := mul_le_mul_of_nonneg_right hx (show 0 ≤ t * G F t ^ 4 by positivity)
    have hk : 0 ≤ fourthLoss L H := by unfold fourthLoss; positivity
    norm_num at hm
    linarith only [he, hm, hk]
  · have hg : t * G F t ≤ 1 := by
      exact (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hF
        (f := fun i => exp (-(pt i*t))) (fun _ _ _ => (exp_pos _).le)) ht.le).trans (geometric_pt t N)
    have ha : G F t ≤ 2 * (H:ℝ) * (L:ℝ) := by
      rw [u, not_le, div_lt_iff₀ (by positivity : 0 < (L:ℝ))] at hh
      apply le_of_mul_le_mul_left _ ht
      linarith
    have hz : 0 ≤ ∑ s ∈ range (2*N+H), meanReps F H s ^ 2 * exp (-(den s*t)) :=
      sum_nonneg fun _ _ => by positivity
    apply le_add_of_nonneg_of_le hz
    calc
      _ ≤ t * G F t ^ 4 := mul_le_of_le_one_left (by positivity)
        (sub_le_self _ (u_pos (by omega)).le)
      _ = (t * G F t) * G F t ^ 3 := by ring
      _ ≤ 1 * (2 * (H:ℝ) * (L:ℝ)) ^ 3 := mul_le_mul hg
        (pow_le_pow_left₀ (G_nn F t) ha 3) (pow_nonneg (G_nn _ _) _) zero_le_one
      _ = _ := one_mul _

lemma uniform_fourth {F : Finset ℕ} {N H L : ℕ} (hF : F ⊆ range N)
    (hp : 0 < H) (hL : 4 ≤ L) :
    (1-u L) * (∫ t in cut N..1, t * G F t ^ 4) ≤ blended F N H + fourthLoss L H := by
  have ha : IntervalIntegrable (fun t => t * G F t ^ 4) volume (cut N) 1 :=
    (continuous_id.mul ((G_cont F).pow _)).intervalIntegrable _ _
  have hb : IntervalIntegrable (fun t => ∑ s ∈ range (2*N+H),
      meanReps F H s ^ 2 * exp (-(den s*t))) volume (cut N) 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi := intervalIntegral.integral_mono_on (cut_le N) (ha.const_mul (1-u L))
    (hb.add (intervalIntegrable_const (c := fourthLoss L H)))
    (fun _ hx => uniform_mean hF hp hL ((cut_pos _).trans_le hx.1))
  rw [intervalIntegral.integral_add hb intervalIntegrable_const, intervalIntegral.integral_const,
      smul_eq_mul, laplace_sum N (2*N+H) (fun s => meanReps F H s ^ 2),
      intervalIntegral.integral_const_mul] at hi
  refine hi.trans (add_le_add ?_ (mul_le_of_le_one_left (by unfold fourthLoss; positivity)
    (sub_le_self _ (cut_pos _).le)))
  refine sum_le_sum fun s _ => ?_
  rw [div_eq_mul_one_div (meanReps _ _ _ ^ 2)]
  exact mul_le_mul_of_nonneg_left (laplace_le _ (den_pos _)) (sq_nonneg _)

lemma endpoint_Young {d r w η : ℝ} (hd : 0 < d) (he : 0 < η) :
    r*w ≤ η * (r^2/d) + d*w^2 / η := by
  field_simp
  nlinarith [sq_nonneg (η*r - d*w)]

lemma weight_sq (N : ℕ) : ∑ s ∈ range (2*N), den s * (cut N + 1 / den s^2)^2 ≤ 10 := by
  have h (s : ℕ) (hs : s ∈ range (2*N)) :
      den s * (cut N + 1 / den s^2)^2 ≤ 4 * cut N + 2 * (1 / den s^2) := by
    have hy : den s ≤ 2 * pt N := by
      have ha : (s:ℝ) ≤ ↑(2*N:ℕ) := by exact_mod_cast (mem_range.mp hs).le
      push_cast at ha
      unfold den pt
      linarith
    have hz : den s * cut N ^ 2 ≤ 2 * cut N := by
      unfold cut
      have := pt_pos N
      field_simp
      linarith
    have hx : den s * (1 / den s^2)^2 ≤ 1 / den s^2 := by
      have := den_pos s
      field_simp
      exact den_ge s
    have he := mul_nonneg (den_pos s).le (sq_nonneg (cut N - 1 / den s ^ 2))
    linarith
  apply (sum_le_sum h).trans
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← Finset.mul_sum]
  have hl : (↑(2*N:ℕ):ℝ) * cut N ≤ 2 := by
    unfold cut pt
    push_cast
    field_simp
    linarith
  linarith [summable_loss (2*N)]

lemma uniform_second {F : Finset ℕ} {N : ℕ} {η : ℝ} (hF : F ⊆ range N) (he : 0 < η) :
    firstMoment F N ≤ (∫ t in cut N..1, G F t ^ 2) + η * energy F N + 10/η := by
  simp_rw [G_sq_eq hF]
  rw [laplace_sum N (2*N) (reps F)]
  apply le_trans _ (add_le_add_right (div_le_div_of_nonneg_right (weight_sq N) he.le) _)
  rw [energy, Finset.mul_sum, Finset.sum_div, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [div_eq_mul_one_div]
  have h := mul_le_mul_of_nonneg_left (laplace_ge N (den_pos s)) (reps_nn F s)
  linarith only [h, endpoint_Young (r := reps F s) (w := cut N + 1 / den s^2) (den_pos s) he]

lemma reps_sq_ge (F : Finset ℕ) (s : ℕ) : reps F s ≤ reps F s ^ 2 := by
  unfold reps countAt
  exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) _

lemma firstMoment_energy (F : Finset ℕ) (N : ℕ) : firstMoment F N ≤ energy F N :=
  sum_le_sum fun s _ => div_le_div_of_nonneg_right (reps_sq_ge F s) (den_pos s).le

lemma energy_nn (F : Finset ℕ) (N : ℕ) : 0 ≤ energy F N :=
  sum_nonneg fun s _ => div_nonneg (sq_nonneg _) (den_pos s).le

def localLoss (b : ℝ) (L H : ℕ) :=
  10*b/u L + 37 * slope b / 315 * 160 + fourthLoss L H

lemma localLoss_nn {b : ℝ} (hb : 4 ≤ b) (L H : ℕ) : 0 ≤ localLoss b L H := by
  unfold localLoss u slope fourthLoss
  positivity

lemma uniform_tangent {F : Finset ℕ} {N H L : ℕ} {b : ℝ}
    (hF : F ⊆ range N) (hp : 0 < H) (hL : 4 ≤ L) (hb : 4 ≤ b) :
    (1-u L) * (b * firstMoment F N) ≤ diagTerm F / 315 + blended F N H +
      price b * log (pt N) + b * u L * energy F N + localLoss b L H := by
  have he := u_pos (show 0 < L by omega)
  have h₀ : 0 ≤ slope b := sqrt_nonneg _
  have h₁ := mul_le_mul_of_nonneg_left (uniform_second hF he) (by linarith : 0 ≤ b)
  have h₂ := mul_le_mul_of_nonneg_left (deviation_lower hF)
    (by positivity : 0 ≤ 37 * slope b / 315)
  have h₃ : b * firstMoment F N ≤ diagTerm F / 315 +
      (∫ t in cut N..1, t * G F t ^ 4) + price b * log (pt N) +
      b * u L * energy F N + (10*b/u L + 37 * slope b / 315 * 160) := by
    rw [mul_div_right_comm]
    linarith only [h₁, h₂, integrated_tangent F N hb, diagonal_le F N]
  have ha := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 1 - u L by linarith [u_le hL])
  have ht : 0 ≤ u L * (diagTerm F / 315 + price b * log (pt N) +
      b * u L * energy F N + (10*b/u L + 37 * slope b / 315 * 160)) := by
    have := log_nonneg (pt_ge N)
    have := diagTerm_nn F
    have := energy_nn F N
    unfold price
    positivity
  unfold localLoss
  linarith only [ha, ht, uniform_fourth hF hp hL]

def uniformLoss (b : ℝ) (L : ℕ) := localLoss b L (L^2) + truncLoss L (L^2)

/-- The finite fourth-moment inequality, with no sparsity or cap hypothesis. -/
theorem uniform_logarithmic {F : Finset ℕ} {N L : ℕ} {b : ℝ}
    (hF : F ⊆ range N) (hL : 4 ≤ L) (hb : 4 ≤ b) :
    b * firstMoment F N - energy F N ≤
      price b * log (pt N) + 4*b*u L*energy F N + uniformLoss b L := by
  have he := u_pos (show 0 < L by omega)
  have hp : 0 < L^2 := by positivity
  have ht := mul_le_mul_of_nonneg_left (uniform_tangent hF hp hL hb)
    (show 0 ≤ 1 - 2*u L by linarith [u_le hL])
  have hn : 0 ≤ u L * (price b * log (pt N) +
      b * u L * energy F N + localLoss b L (L^2)) := by
    have := log_nonneg (pt_ge N)
    have := energy_nn F N
    have := localLoss_nn hb L (L^2)
    unfold price
    positivity
  have h₁ := mul_le_mul_of_nonneg_left (firstMoment_energy F N)
    (show 0 ≤ b * u L by positivity)
  have h₂ : 0 ≤ u L ^ 2 * (b * firstMoment F N) := by
    have : 0 ≤ firstMoment F N := sum_nonneg fun s _ => div_nonneg (reps_nn _ s) (den_pos _).le
    positivity
  unfold uniformLoss
  linarith only [ht, hn, h₁, h₂, uniform_split hF hL rfl]

end Erdos749
