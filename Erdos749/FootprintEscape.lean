import Erdos749.FootprintSeries

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Projection

variable {F G : Finset ℕ} {p q a b k s D T : ℕ}

open Erdos749.Width
variable {A : Set ℕ} {C : ℝ} {m i j n : ℕ}

/-!
Any uniformly square-root-sized footprint at unbounded moduli,
however widely spaced, is incompatible with positive upper density.
-/

theorem residue_escape (hc : GlobalCap A C) (hd : 0 < (A+A).upperDensity) :
    Tendsto (fun q : ℕ => ((classes A q).card:ℝ) / √(q:ℝ)) atTop atTop := by
  let f (q : ℕ) := toll A (Nat.log 4 q)
  have he : Tendsto f atTop (nhds 0) :=
    (toll_summable hc hd).tendsto_atTop_zero.comp (nat_log_limit (by decide : 1 < 4))
  refine tendsto_atTop.2 ?_
  intro R
  let B := max R 1
  have hb : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  filter_upwards [he.eventually_lt_const (show 0 < 1 / (4*B^2) by positivity),
    eventually_gt_atTop 0] with q hq hp
  let j := Nat.log 4 q
  have he' : (4:ℝ)^j / (envelope A (4^j):ℝ)^2 < 1/(4*B^2) := hq
  have hn := envelope_pos (nonempty_of_upper hd) (4^j)
  have ha := (div_lt_div_iff₀ (by positivity) (by positivity)).mp he'
  have hu : (q:ℝ) < 4^(j+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 4) q
  have hL : 4^j ≤ q := Nat.pow_log_le_self _ hp.ne'
  refine (le_max_left R 1).trans ?_
  rw [le_div_iff₀ (by positivity)]
  refine LE.le.trans ?_ (Nat.cast_le.mpr (envelope_le A hL hp))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]
  rw [pow_succ] at hu
  linarith only [ha,mul_le_mul_of_nonneg_right hu.le (sq_nonneg B)]

theorem sparse_moduli_zero (hc : GlobalCap A C) {R : ℝ}
    (h : ∃ᶠ q : ℕ in atTop, ((classes A q).card:ℝ) ≤ R * √(q:ℝ)) :
    (A+A).upperDensity = 0 := by
  have hl : ∀ᶠ N in atTop, 0 ≤ (A+A).partialDensity Set.univ N :=
    Eventually.of_forall fun N => by
      rw [partial_eq]
      exact div_nonneg (preCount_nn _ _) (Nat.cast_nonneg _)
  have hu : ∀ᶠ N in atTop, (A+A).partialDensity Set.univ N ≤ 1 :=
    Eventually.of_forall (partial_le_one _)
  refine le_antisymm ?_ (le_limsup_of_le
    (isBoundedUnder_of_eventually_le hu) (by
      intro b hb
      obtain ⟨_,h₁,h₂⟩ := (hl.and hb).exists
      exact h₁.trans h₂))
  by_contra! hd
  obtain ⟨q,hq,hn,hp⟩ := (h.and_eventually (((residue_escape hc hd).eventually_gt_atTop R).and
    (eventually_gt_atTop 0))).exists
  exact hq.not_gt ((lt_div_iff₀ (by positivity : 0 < √(q:ℝ))).mp hn)

end Erdos749.Projection
