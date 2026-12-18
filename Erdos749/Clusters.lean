import Erdos749.ClusterDensity

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Packets.Clusters

variable {h K : ℕ}

open Real

/-!
Arbitrarily many prescribed log-log scales on a single infinite set.
The ordered cap grows *linearly* in h; it is not uniform in h.
-/

def slowRatio (n : ℕ) := ⌊log (log (n:ℝ))⌋₊

lemma ratio_limit : Tendsto slowRatio atTop atTop :=
  tendsto_nat_floor_atTop.comp
    (tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

lemma ratio_size : ∀ᶠ n in atTop, slowRatio n ^ 2 ≤ 2*n := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1]
    with n hn hl
  change 1 ≤ log (n:ℝ) at hl
  have he : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp := zero_le_one.trans hl
  have ht := pow_div_factorial_le_exp (log (n:ℝ)) hp 2
  rw [exp_log he] at ht
  norm_num [Nat.factorial] at ht
  have hh : (slowRatio n : ℝ) ≤ log n := (Nat.floor_le (log_nonneg hl)).trans
    (log_le_self hp)
  have hh' : (slowRatio n : ℝ)^2 ≤ 2*n :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2).trans (by linarith only [ht])
  exact_mod_cast hh'

lemma schedule_growth {f : ℕ → ℕ} (ht : Tendsto f atTop atTop)
    (hs : ∀ᶠ n in atTop, f n ^ 2 ≤ 2*n) (h K R : ℕ) :
    ∀ᶠ X in atTop, threshold h K < f X ∧ ready K (f X) R < X := by
  filter_upwards [hs,ht.eventually_gt_atTop (threshold h K),
    ht.eventually_gt_atTop (4*(K+6)*R^2)] with X hx hy hR
  have hp := ratio_pos hy
  refine ⟨hy,?_⟩
  unfold ready
  linarith only [Nat.mul_lt_mul_of_pos_right hR hp,hx]

lemma slow_scalable (h K : ℕ) : Scalable h K slowRatio := by
  intro R
  exact ((eventually_ge_atTop R).and
    (schedule_growth ratio_limit ratio_size h K R)).exists

/-- At every sufficiently large starting X there is a *finite*, nested
solution at the exact h prescribed endpoints and with all mixed bounds. -/
theorem finite_loglog (hh : 0 < h) (K : ℕ) :
    ∀ᶠ X in atTop, ∃ P : ℕ → Finset ℕ, Monotone P ∧
      (∀ i, P i ⊆ range (X*slowRatio X^i)) ∧
      (∀ i < h, (K+6)*(holes (P i) (X*slowRatio X^i)).card ≤ 372*(X*slowRatio X^i)) ∧
      (∀ i j n, ways (P i) (P j) n ≤ 144*(64*K+20)*(2*h+4) + 48) := by
  filter_upwards [schedule_growth ratio_limit ratio_size h K 7] with X hx
  exact finite_geometric hh hx.1 hx.2

/-- Moreover *one infinite set* realizes such an h-tuple infinitely often,
with bounded total multiplicity, not merely pairwise bounds. -/
theorem infinite_loglog (hh : 0 < h) {ε : ℝ} (he : 0 < ε) :
    ∃ A : Set ℕ, (∀ n, sumRep A n ≤ 144*(64*⌈372/ε⌉₊+20)*(2*h+4) + 48) ∧
      (A+A).lowerDensity = 0 ∧
      ∃ᶠ X in atTop, ∀ i < h, 1-ε ≤ (A+A).partialDensity Set.univ (X*slowRatio X^i) := by
  let K := ⌈372/ε⌉₊
  obtain ⟨A,hc,hz,hg⟩ := recurring hh (slow_scalable h K)
  have hK : 372 / ((K:ℝ)+6) ≤ ε := by
    have hu := (div_le_iff₀ he).mp (show 372/ε ≤ (K:ℝ) from Nat.le_ceil _)
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact ⟨A,hc,hz,hg.mono fun _ hx i hi => (sub_le_sub_left hK 1).trans (hx i hi)⟩

end Erdos749.Packets.Clusters
