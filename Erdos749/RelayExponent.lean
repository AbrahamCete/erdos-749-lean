import Erdos749.RelayAssemble

open Finset Real AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Relay

open Filter

def exponent (m g : ℕ) : ℝ := 1/2 - 19/((m:ℝ)*g)

lemma Plan.margin (a : Plan) :
    exponent a.m a.g * ((a.D+4:ℕ):ℝ) < a.net := by
  have hm : 0 < (a.m:ℝ) := by exact_mod_cast a.pos
  have hg : 0 < (a.g:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 128) a.hg
  have h : b + 4 ≤ a.e := le_trans (by decide) a.e_large
  rw [Plan.net,Nat.cast_sub h]
  unfold Plan.D Plan.h Plan.b Plan.e exponent
  push_cast
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

variable {m g : ℕ}

/-- An explicit bound with an inverse-logarithmic saving in the exponent
deficit. The number of clocks and the base are fixed *before* N varies. -/
theorem power_growth (hm : 1 ≤ m) (hg : 128 ≤ g) (ho : 2^m ≤ 2*g)
    {α : ℝ} (ha : α ≤ exponent m g) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2*g) ∧
      ∀ᶠ N : ℕ in atTop, (N:ℝ)^α ≤ ((Erdos749.box A N).card : ℝ) := by
  let a : Plan := ⟨⟨m,hm⟩,g,hg,ho⟩
  obtain ⟨A,hA,hc,h⟩ := a.growth
  exact ⟨A,hA,hc,h α (lt_of_le_of_lt (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _))
    a.margin)⟩

theorem logarithmic (hg : 128 ≤ g) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2*g) ∧
      ∀ᶠ N : ℕ in atTop,
        (N:ℝ)^(1/2 - 19/(((Nat.log 2 g : ℕ) + 1 : ℝ)*g)) ≤ ((Erdos749.box A N).card : ℝ) := by
  apply power_growth (m := Nat.log 2 g+1) (by omega) hg
  · rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ (by omega))
  · simp [exponent]

/-- Every positive loss coefficient works for all sufficiently large g. -/
theorem asymptotic {c : ℝ} (hc : 0 < c) :
    ∀ᶠ g : ℕ in atTop, ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2*g) ∧
      ∀ᶠ N : ℕ in atTop, (N:ℝ)^(1/2-c/g) ≤ ((Erdos749.box A N).card : ℝ) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (19/c)
  have hm₀ : (0:ℝ) < m := lt_trans (by positivity) hm
  have hm₁ : 1 ≤ m := by exact_mod_cast hm₀
  rw [div_lt_iff₀ hc] at hm
  filter_upwards [eventually_ge_atTop (2^m), eventually_ge_atTop 128] with g ho hg
  apply power_growth hm₁ hg (by omega)
  unfold exponent
  apply sub_le_sub_left
  rw [← div_div]
  exact div_le_div_of_nonneg_right ((div_lt_iff₀ hm₀).mpr (by linarith)).le (by positivity)

end Erdos749.Relay
