import Erdos749.SlopeCounting

open Finset Real Filter Module Erdos749.Packets Erdos749.Projection AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Affine

variable {p a b k u r D R H N : ℕ} {S T : Finset ℕ} {θ ε ρ : ℝ}

/-!
Uniform subexponential growth at exponential height in any family of
rational slopes of at most linear multiplicative rank.
-/

lemma choose_prices (ht : 1 < θ) (u R : ℕ) :
    ∃ (ρ : ℝ) (D : ℕ), 0 < ρ ∧ ρ < 1 ∧ 0 < D ∧ (price ρ D ^ R / ρ^u)^2 < θ := by
  let f := fun n : ℕ => 1-(1/2:ℝ)^n
  have hf : Tendsto f atTop (nhds 1) := by
    simpa [f] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_sub 1
  have hu : Tendsto (fun n => (1/f n ^ u)^2) atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).div (hf.pow u) (by simp)).pow 2
  obtain ⟨n,hn,hn'⟩ := ((hu.eventually (gt_mem_nhds ht)).and
    (eventually_gt_atTop 0)).exists
  have hp : 0 < f n := sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) hn'.ne')
  have hr : f n < 1 := sub_lt_self _ (by positivity)
  have he : Tendsto (price (f n)) atTop (nhds 1) := by
    unfold price
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hr).const_sub 1).inv₀
      (by norm_num)
  have hd : Tendsto (fun D => (price (f n) D ^ R / f n ^ u)^2) atTop
      (nhds ((1/f n ^ u)^2)) := by
    simpa using ((he.pow R).div_const (f n ^ u)).pow 2
  obtain ⟨D,h₁,h₂⟩ := ((hd.eventually (gt_mem_nhds hn)).and (eventually_gt_atTop 0)).exists
  exact ⟨f n,D,hp,hr,h₂,h₁⟩

lemma absorb_rates (ht : 1 < θ) (he : 0 < ε) {c : ℝ} (hc : 0 ≤ c) (hl : c < θ) (B : ℝ) :
    ∀ᶠ r : ℕ in atTop, 1 + B*c^r ≤ ε*θ^r := by
  have ht' : 0 < θ := by linarith
  have h₁ := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ 1/θ by positivity)
    ((div_lt_one ht').mpr ht)
  have h₂ := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ c/θ by positivity)
    ((div_lt_one ht').mpr hl)).const_mul B
  have h := h₁.add h₂
  rw [mul_zero,add_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds he)] with r hr
  rw [div_pow,one_pow,div_pow,← mul_div_assoc,← add_div] at hr
  exact ((div_lt_iff₀ (by positivity)).mp hr).le

theorem slope_rate (ht : 1 < θ) (he : 0 < ε) (u R : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∀ (U : Finset ℚ) (V : Finset Profile),
      (∀ x ∈ U, x = 0 ∨ small (2^(u*r)) x) → (∀ x ∈ U, profile x ∈ hull V) →
      V.card ≤ R*r → (U.card:ℝ) ≤ ε*θ^r := by
  obtain ⟨ρ,D,h,hr,hd,hc⟩ := choose_prices ht u R
  filter_upwards [absorb_rates ht he (sq_nonneg _) hc (2*((price ρ 1)^(2^D))^2)]
    with r hh U V hu hv hb
  exact (small_slope_count hu hv hb h hr hd).trans hh

end Erdos749.Affine
