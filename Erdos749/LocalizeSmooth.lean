import Erdos749.LocalizeTarget

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Localize

/-! Spread the square-root kernel over a uniform initial window.
Its self-convolution is exactly flat as soon as both windows fit.
This removes the large early marginals without a long recovery tail. -/

open Cubic
variable {K n : ℕ}

def box (K : ℕ) : Seq := fun i => if i < K then (K:ℝ)⁻¹ else 0
def smooth (K : ℕ) : Seq := central ⋆₀ box K

lemma central_prefix (K : ℕ) : ∑ i ∈ range K, central i = 2*K*central K := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    linarith only [central_step k]

lemma smooth_nonneg (K n : ℕ) : 0 ≤ smooth K n := by
  rw [smooth,via_range]
  refine sum_nonneg fun i _ => mul_nonneg (central_pos _).le ?_
  unfold box
  split <;> positivity

lemma window (K n : ℕ) :
    smooth K n = (2*((n+1:ℕ):ℝ)*central (n+1) -
      2*((n+1-K:ℕ):ℝ)*central (n+1-K)) * (K:ℝ)⁻¹ := by
  have he : (range (n+1)).filter (fun i => n-i < K) =
      range (n+1) \ range (n+1-K) := by ext; simp; omega
  rw [smooth,via_range,← central_prefix,← central_prefix,← sum_sdiff_eq_sub (range_mono (by omega))]
  simp only [box,mul_ite,mul_zero,← sum_filter,he,Finset.sum_mul]

lemma smooth_bound (hk : 0 < K) (n) : smooth K n ≤ 2*central (n+1) := by
  rw [window,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  have he : ((n+1:ℕ):ℝ) ≤ ((n+1-K:ℕ):ℝ) + K := by
    exact_mod_cast show n+1 ≤ n+1-K + K by omega
  linarith only [mul_le_mul_of_nonneg_right he (central_pos (n+1)).le,
    mul_le_mul_of_nonneg_left (central_anti (show n+1-K ≤ n+1 from Nat.sub_le _ _))
      (Nat.cast_nonneg (α := ℝ) (n+1-K))]

lemma smooth_square (hk : 0 < K) (n) : K * smooth K n ^ 2 ≤ 4 := by
  have hc : ((n+1:ℕ):ℝ) * central (n+1)^2 ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
      (sq_nonneg _)).trans (central_sq _)
  by_cases hn : K ≤ n+1
  · have hh := pow_le_pow_left₀ (smooth_nonneg K n) (smooth_bound hk n) 2
    have hu := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn : (K:ℝ) ≤ (n+1:ℕ)) (sq_nonneg
      (central (n+1)))
    linarith only [hc,hu,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) K)]
  · have hh : smooth K n * (K:ℝ) = 2*((n+1:ℕ):ℝ)*central (n+1) := by
      rw [window,Nat.sub_eq_zero_of_le (by omega : n+1 ≤ K)]
      simp [hk.ne']
    have hh2 := congrArg (· ^ 2) hh
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < K by positivity)
    linarith only [hh2, mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) (n+1)),
      (Nat.cast_le.mpr (le_of_not_ge hn) : ((n+1:ℕ):ℝ) ≤ K)]

lemma average (hk : 0 < K) (x : Seq) (n) (hx : ∀ i, x i ≤ 1) :
    (box K ⋆₀ x) n ≤ 1 := by
  have he : (range (n+1)).filter (· < K) = range (min (n+1) K) := by
    ext; simp
  rw [via_range]
  simp only [box,ite_mul,zero_mul,← sum_filter,he]
  refine (sum_le_card_nsmul _ _ (K:ℝ)⁻¹ (fun i _ =>
    mul_le_of_le_one_right (by positivity) (hx _))).trans ?_
  rw [nsmul_eq_mul,card_range,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast min_le_right _ _

lemma saturated (hk : 0 < K) {m : ℕ} (x : Seq) (hx : ∀ i ≥ m, x i = 1)
    (hn : m+K ≤ n) : (box K ⋆₀ x) n = 1 := by
  have he : (range (n+1)).filter (· < K) = range K := by ext; simp; omega
  rw [via_range]
  simp only [box,ite_mul,zero_mul,← sum_filter,he]
  calc
    _ = ∑ _ ∈ range K, (K:ℝ)⁻¹ :=
      sum_congr rfl fun i hi => by rw [hx _ (by have := mem_range.mp hi; omega),mul_one]
    _ = _ := by simp [hk.ne']

lemma flat (K) : smooth K ⋆₀ smooth K = box K ⋆₀ (box K ⋆₀ fun _ => 1) := by
  rw [smooth,conv_comm central,conv_assoc,
    conv_comm central (box K ⋆₀ central),conv_assoc _ _ central,cc]

end Erdos749.Moment.Localize
