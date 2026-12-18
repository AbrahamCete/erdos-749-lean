import Erdos749.Windows

open Finset MeasureTheory Real Filter AdditiveCombinatorics
open scoped Pointwise Classical
noncomputable section
namespace Erdos749

/-!
Scale-local and density consequences, without assuming the sumset
has a natural density. Window constants are uniform even over A.
-/

lemma window_full (S : Set ℕ) {K N : ℕ} (hk : K ≤ N) :
    Angular.width K N ≤ window S K N + window Sᶜ K N + 1 := by
  rw [window_eq S hk, window_eq Sᶜ hk,Angular.width]
  linarith only [complement_harmonic S N,complement_harmonic S K,
    harmonic_ge N,harmonic_le K]

/-- Cap-free split-angle inequality, uniform for all intervals [K,N).
The endpoint term equals the squared number of elements below K divided
by K+1; in particular this is a bounded error whenever A(x) = O(√x). -/
theorem window_hole_tail {p : ℝ} (hp : Angular.sevenBound < p) :
    ∃ B ≥ (0:ℝ), ∀ (A : Set ℕ) {K N : ℕ}, K ≤ N →
      (1-p) * (log (pt N) - log (pt K)) + window (level A 4) K N / 3 ≤
      window (A+A)ᶜ K N + (1001/12000) *
        (∑ s ∈ Ico K N, penalty 3 (sumRep A s) / den s) +
        B * (1 + Angular.endpoint A K) := by
  rw [← Angular.seven_exact] at hp
  obtain ⟨B,hB,hb⟩ := Angular.reward_window Angular.Seven.limited hp
  refine ⟨1+B/12,by positivity,?_⟩
  intro A K N hk
  have hh := (seven_window_pay A K N).trans (hb A hk)
  have he := window_full (A+A) hk
  unfold Angular.width at he hh
  push_cast at hh
  linarith only [he,hh,Angular.endpoint_nn A K]

/-- A lower bound on the upper natural density of values represented
at least eight times, for every eventual upper bound C ≥ 8. -/
theorem angular_high_density {A : Set ℕ} {C : ℝ} (hC : 8 ≤ C)
    (h : ∀ᶠ n in atTop, (sumRep A n:ℝ) ≤ C) :
    12 * ((A+A).lowerDensity - Angular.sevenBound) + 4 * (level A 4).lowerDensity ≤
      (1001/1000) * ((C-2)*(C-6) * (high A 8).upperDensity) := by
  let a := (C-2)*(C-6) * (high A 8).upperDensity
  let b := 12 * ((A+A).lowerDensity - Angular.sevenBound) + 4 * (level A 4).lowerDensity
  by_contra! h'
  let d := (b - (1001/1000)*a) / 32
  have hd : 0 < d := div_pos (sub_pos.mpr h') (by norm_num)
  obtain ⟨N,h₁,h₂,h₃,h₄,hl⟩ := ((Angular.uniform_rewards
    (lt_add_of_pos_right Angular.sevenBound hd)).and ((harmonic_from_lower (A+A) hd).and
    ((harmonic_from_lower (level A 4) hd).and
    ((penalty_logUpper hC h (a+d) (lt_add_of_pos_right a hd)).and
    (log_tendsto.eventually_gt_atTop 0))))).exists
  have hx : 0 < (b-(1001/1000)*a-30*d)*log (pt N) :=
    mul_pos (by unfold d; linarith only [show (1001/1000)*a < b from h']) hl
  unfold b at hx
  linarith only [h₁ A,h₂,h₃,h₄,hx,mul_pos hd hl]

end Erdos749
