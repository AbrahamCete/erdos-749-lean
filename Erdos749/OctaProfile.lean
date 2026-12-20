import Erdos749.OctaSquares

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Octa

/-! The row price is affordable just below mean two. Removing a
finite initial segment makes the diagonal loss and the off-centre
rows small, uniformly in the length of the ambient interval. -/

variable {a : Coin} {σ u : ℝ}

lemma cubic (i : ℕ) : central i ^ 3 ≤ 2*(central i - central (i+1)) := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < i+1 by positivity)
  have he := mul_le_mul_of_nonneg_right (central_sq i) (central_pos i).le
  linarith only [he,central_step i]

lemma fourth (N : ℕ) (h : ∀ i, a.p i ≤ 2*central i) (hs : ∀ i, a.p i ≤ σ) :
    ∑ i ∈ range N, a.p i ^ 4 ≤ 16*σ := by
  have hp := (a.pos 0).trans (hs _)
  calc
    _ ≤ ∑ i ∈ range N, 16*σ*(central i - central (i+1)) := by
      refine sum_le_sum fun i _ => ?_
      have hc := pow_le_pow_left₀ (a.pos _) (h i) 3
      rw [pow_succ']
      refine (mul_le_mul (hs _) hc (pow_nonneg (a.pos _) _) hp).trans ?_
      linarith only [mul_le_mul_of_nonneg_left (cubic i) hp]
    _ ≤ _ := by
      rw [← Finset.mul_sum,sum_range_sub',central]
      exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (central_pos _).le)

lemma total_le (hu : 0 ≤ u) (h : ∀ i, a.p i ≤ (profile u).p i) (n) : a.total n ≤ u := by
  calc
    _ ≤ ∑ i ∈ slots n, 2*u*raw n i := sum_le_sum fun i _ =>
      (mul_le_mul (h i) (h (n-i)) (a.pos _) ((profile u).pos _)).trans (profile_le hu _ _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      linarith only [mul_le_mul_of_nonneg_left (raw_half n).2 hu]

lemma price_arith (hu : 0 ≤ u) (h : u ≤ 2) (hs : σ = (2-u)/128) :
    u^2/2 + 16*(σ^2*u) + 4*(16*σ) ≤ 2*(1-σ)^4 := by
  have hs₀ : 0 ≤ σ := by linarith
  have hs₁ : σ ≤ 1 := by linarith
  have ht : σ^2*u ≤ 2*σ := by
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans (by nlinarith)
  have hl : 1-4*σ ≤ (1-σ)^4 := by
    linarith only [mul_nonneg (sq_nonneg σ) (show 0 ≤ (σ-2)^2 + 2 by positivity)]
  nlinarith only [ht,hl,hs₀,hs,mul_le_mul_of_nonneg_left h hu]

theorem price_profile (hu : 0 < u) (h : u < 2) :
    ∀ᶠ K in atTop, ∀ N, Priced (Exposure.trim (profile u) K) (range N) := by
  let σ := (2-u)/128
  have hs : 0 < σ := by unfold σ; linarith
  have hs' : σ ≤ 1 := by unfold σ; linarith
  obtain ⟨B,hB⟩ := eventually_atTop.1 ((Marked.vanishes u).eventually_le_const hs)
  filter_upwards [eventually_ge_atTop B] with K hK
  intro N
  let a := Exposure.trim (profile u) K
  have hx (i) : a.p i ≤ (profile u).p i := by
    by_cases hi : i < K
    · simpa only [a,Exposure.trim,ite_eq_left hi] using (profile u).pos i
    · simp [a,Exposure.trim,hi]
  have hy (i) : a.p i ≤ σ := by
    by_cases hi : i < K
    · simpa only [a,Exposure.trim,ite_eq_left hi] using hs.le
    · exact (hx i).trans (hB i (by omega))
  have hr : √(2*u) ≤ 2 := (sqrt_le_iff).mpr ⟨by norm_num,by linarith⟩
  have hz (i) : a.p i ≤ 2 * central i :=
    (hx i).trans ((min_le_right _ _).trans (mul_le_mul_of_nonneg_right hr (central_pos i).le))
  apply priced hy (total_le hu.le hx) hs'
  linarith only [fourth N hz hy,price_arith hu.le h.le (show σ = (2-u)/128 from rfl)]

end Erdos749.Moment.Octa
