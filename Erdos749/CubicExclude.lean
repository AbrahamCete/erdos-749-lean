import Erdos749.CubicScores

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Cubic

/-! Optimality among all vanishing product profiles.
Bounds are uniform: no limit of the means is assumed. -/

variable {a : Coin} {n t g : ℕ}

lemma small_late (ha : Tendsto a.p atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ i ∈ slots n, a.prob n i ≤ 1/1000 := by
  obtain ⟨B,hB⟩ := eventually_atTop.1
    (ha.eventually_le_const (by norm_num : (0:ℝ)<1/1000))
  filter_upwards [eventually_ge_atTop (2*B)] with n hn
  intro i hi
  rw [slots,mem_range] at hi
  exact (mul_le_of_le_one_left (a.pos _) (a.bound i)).trans (hB _ (by omega))

lemma Matches.mean (h : Matches a t g n) (ht : 1 ≤ t) : a.total n ≤ g := by
  obtain ⟨s,u,hu,he⟩ := h
  have hm := he 0 (Nat.zero_le _)
  simp only [moment_zero,fall,Nat.descFactorial_zero,Nat.cast_one,mul_one] at hm
  rw [← moment_one,← he 1 ht]
  conv_rhs => rw [← one_mul (g:ℝ),← hm,Finset.sum_mul]
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hu i hi).2.2
  simpa [fall] using (hu i hi).2.1

lemma three_below (h : Matches a 2 3 n) :
    moment a 2 n - 3*a.total n + 3 ≤ 0 := by
  obtain ⟨s,u,hu,he⟩ := h
  have hp (i) (hi : i ∈ s) : u i*(fall 2 i-3*fall 1 i+3*fall 0 i) ≤ 0 := by
    obtain ⟨hl,hh,hp⟩ := hu i hi
    apply mul_nonpos_of_nonneg_of_nonpos hp
    interval_cases i <;> norm_num [fall,Nat.descFactorial]
  have hs := sum_nonpos hp
  simp only [mul_add,mul_sub,mul_left_comm (u _) 3,sum_sub_distrib,
    sum_add_distrib,← mul_sum,he 2 le_rfl,he 1 (by decide),he 0 (by decide),
    moment_one,moment_zero,mul_one] at hs
  exact hs

lemma seven_below (h : Matches a 4 7 n) :
    84-84*a.total n+37*moment a 2 n-9*moment a 3 n+moment a 4 n ≤ 0 := by
  obtain ⟨s,u,hu,he⟩ := h
  have hp (i) (hi : i ∈ s) :
      u i*(84*fall 0 i-84*fall 1 i+37*fall 2 i-9*fall 3 i+fall 4 i) ≤ 0 := by
    obtain ⟨hl,hh,hp⟩ := hu i hi
    apply mul_nonpos_of_nonneg_of_nonpos hp
    have hh' := quartic_sign i hh
    rw [ite_eq_right (by omega : i ≠ 0)] at hh'
    simpa only [show fall 0 i = 1 by simp [fall],mul_one] using hh'
  have hs := sum_nonpos hp
  simp only [mul_add,mul_sub,mul_left_comm (u _) 84,mul_left_comm (u _) 37,
    mul_left_comm (u _) 9,sum_sub_distrib,sum_add_distrib,← mul_sum,
    he 4 le_rfl,he 3 (by decide),he 2 (by decide),he 1 (by decide),
    he 0 (by decide),moment_one,moment_zero,mul_one] at hs
  exact hs

lemma small_step (hs : ∀ i ∈ slots n, a.prob n i ≤ 1/1000) (j : ℕ) :
    (a.total n-j*(1/1000))*moment a j n ≤ moment a (j+1) n ∧
    moment a (j+1) n ≤ a.total n*moment a j n :=
  a.fac_sandwich (subset_refl _) j hs

lemma exclude_three (hs : ∀ i ∈ slots n, a.prob n i ≤ 1/1000) (hm : Matches a 2 3 n) : False := by
  have h := (small_step hs 1).1
  rw [moment_one,Nat.cast_one] at h
  have h₀ := hm.mean (by decide)
  norm_num at h₀
  linarith only [h,h₀,three_below hm,sq_nonneg (a.total n-3/2)]

lemma exclude_seven (hs : ∀ i ∈ slots n, a.prob n i ≤ 1/1000) (hm : Matches a 4 7 n) : False := by
  have hp : 0 ≤ a.total n := sum_nonneg fun i _ => mul_nonneg (a.pos i) (a.pos _)
  have h₀ := hm.mean (by decide)
  norm_num at h₀
  have h₁ := small_step hs 1
  have h₂ := small_step hs 2
  have h₃ := small_step hs 3
  norm_num only [moment_one,Nat.cast_ofNat,Nat.cast_one] at h₁ h₂ h₃
  have hu : moment a 3 n ≤ (a.total n)^3 := by
    linarith only [h₂.2,mul_le_mul_of_nonneg_left h₁.2 hp]
  have hl : (a.total n)^3-3/1000*(a.total n)^2 ≤ moment a 3 n := by
    linarith only [h₂.1,mul_le_mul_of_nonneg_left h₁.1 hp,h₁.2]
  have he : (a.total n)^4-6/1000*(a.total n)^3 ≤ moment a 4 n := by
    linarith only [h₃.1,mul_le_mul_of_nonneg_left hl hp,hu]
  linarith only [quartic_min (a.total n),seven_below hm,h₀,h₁.1,hu,he,
    pow_le_pow_left₀ hp h₀ 3]

theorem not_three : ¬ Possible 2 3 := by
  rintro ⟨a,ha,hh⟩
  obtain ⟨n,hs,hm⟩ := ((small_late ha).and hh).exists
  exact exclude_three hs hm

theorem not_seven : ¬ Possible 4 7 := by
  rintro ⟨a,ha,hh⟩
  obtain ⟨n,hs,hm⟩ := ((small_late ha).and hh).exists
  exact exclude_seven hs hm

end Erdos749.Moment.Cubic
