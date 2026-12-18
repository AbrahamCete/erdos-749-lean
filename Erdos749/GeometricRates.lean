import Erdos749.PathBudget

open Finset Real Filter Module Erdos749.Packets Erdos749.Projection AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Affine

variable {p a b k u r D R H N : ℕ} {S T : Finset ℕ} {θ ε ρ : ℝ}

variable {F G X : Finset ℕ} {m t : ℚ} {M E : ℝ}

variable {Z : ℕ → Finset ℕ} {n : ℕ} {U V : Finset Line}

/-!
Rate selection for a positive fraction r = ⌊n/d⌋ of the history.
The exponentially many shift pairs fit in the gap between the previous
cap's growth rate and the target. Polynomial losses in height are not
needed; we use the uniform slope estimate at exponential height.
-/

variable {σ β : ℝ} {d : ℕ}

lemma div_bounds (hd : 0 < d) (hn : d ≤ n) :
    d*(n/d) ≤ n ∧ n < d*(n/d+1) ∧ n ≤ (2*d)*(n/d) := by
  have hh := Nat.mod_add_div n d
  have := Nat.mod_lt n hd
  have h₁ := Nat.div_pos hn hd
  have h₂ := Nat.le_mul_of_pos_right d h₁
  rw [mul_add,mul_one,mul_assoc]
  omega

lemma choose_stride (R : ℕ) (hs : 1 < σ) (hb : 1 ≤ β) (ht : β < θ) :
    ∃ d : ℕ, 0 < d ∧ σ*((R:ℝ)+1)^2 ≤ (θ/β)^d := by
  have hp : 0 < β := by linarith
  obtain ⟨d,h⟩ := pow_unbounded_of_one_lt (σ*((R:ℝ)+1)^2) ((one_lt_div hp).mpr ht)
  refine ⟨d,?_,h.le⟩
  by_contra! h₁
  rw [Nat.eq_zero_of_le_zero h₁,pow_zero] at h
  have h₂ := one_le_pow₀ (show 1 ≤ (R:ℝ)+1 by simp) (n := 2)
  exact (hs.trans_le (le_mul_of_one_le_right (by linarith : 0 ≤ σ) h₂)).not_ge h.le

lemma history_gap (hs : 1 < σ) (hb : 1 ≤ β) (ht : β < θ)
    (hd : σ*((R:ℝ)+1)^2 ≤ (θ/β)^d) (hn : d*r ≤ n) :
    (((R:ℝ)+1)^r)^2*β^n*σ^r ≤ θ^n := by
  have hp : 0 < β := by linarith
  have hp' : 0 < σ := by linarith
  have he : (σ*((R:ℝ)+1)^2)^r ≤ (θ/β)^n :=
    (pow_le_pow_left₀ (by positivity) hd r).trans
      (by rw [← pow_mul]; exact pow_le_pow_right₀ ((one_lt_div hp).mpr ht).le hn)
  rw [div_pow,le_div_iff₀ (by positivity),mul_pow,← pow_mul,mul_comm 2,pow_mul] at he
  refine Eq.trans_le ?_ he
  ring

lemma square_root_growth (hs : 1 < σ) : 1 < √σ := by
  simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hs

lemma absorb_window (hd : 0 < d) (hs : 1 < σ) (hst : σ ≤ θ) :
    ∃ η : ℝ, 1 ≤ η ∧ η < θ ∧ ∀ᶠ n : ℕ in atTop, 5*θ^n ≤ η^n*σ^(n/d) := by
  let γ := (√σ)^((d:ℝ)⁻¹)
  have hs' := square_root_growth hs
  have hg : 1 < γ := one_lt_rpow hs' (by positivity)
  have hg' : γ^d = √σ := rpow_inv_natCast_pow (sqrt_nonneg _) hd.ne'
  have hg₀ : 0 < γ := by linarith
  have hσ : 0 < σ := by linarith
  have hθ : 0 < θ := by linarith
  have hg₁ : γ ≤ θ := by
    refine (show γ ≤ γ^d by simpa using pow_le_pow_right₀ hg.le hd).trans ?_
    rw [hg']
    exact (show √σ ≤ σ by nlinarith [sq_sqrt hσ.le]).trans hst
  refine ⟨θ/γ,(one_le_div hg₀).mpr hg₁,div_lt_self hθ hg,?_⟩
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (5*√σ) hs'
  filter_upwards [eventually_ge_atTop (d*(r+1))] with n hn
  have hr' : r ≤ n/d := (Nat.le_div_iff_mul_le hd).mpr
    (by rw [mul_comm]; exact (Nat.mul_le_mul_left d (Nat.le_succ r)).trans hn)
  have hn' := (Nat.le_mul_of_pos_right d (by omega : 0 < r+1)).trans hn
  have ht := (div_bounds hd hn').2.1
  have hu : 5*γ^n ≤ σ^(n/d) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hg.le ht.le)
      (by norm_num : (0:ℝ) ≤ 5)).trans ?_
    rw [pow_mul,hg',pow_succ',← mul_assoc]
    have hh := hr.le.trans (pow_le_pow_right₀ hs'.le hr')
    exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq
      (by rw [← sq,← pow_mul,mul_comm,pow_mul,sq_sqrt hσ.le])
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact (show 5*θ^n*γ^n = θ^n*(5*γ^n) by ring).trans_le
    (mul_le_mul_of_nonneg_left hu (by positivity))

end Erdos749.Affine
