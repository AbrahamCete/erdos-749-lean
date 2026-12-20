import Erdos749.OrchardGrowth

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {c : Size} {G e : ℕ} {α : ℝ}

def limit (c : Size) : ℝ := 1 / 2 - 1 / ((c.R : ℝ) + 1)

lemma fits (hα : α < limit c) : ∃ e ≥ cost c, 0 < e ∧ α * spanBits c e < gain c e := by
  let δ := (c.R : ℝ) - 1 - 2 * α * (c.R + 1)
  have hd : 0 < δ := by
    have hh : 1 / ((c.R : ℝ) + 1) < 1 / 2 - α := by unfold limit at hα; linarith
    rw [div_lt_iff₀ (by positivity)] at hh
    unfold δ
    linarith
  obtain ⟨j, hj⟩ := exists_nat_gt ((8 * α * (c.R + 1) + 1) / δ)
  let e := j + cost c + 1
  have he : 0 < e := by unfold e; omega
  have hh : (8 * α * (c.R + 1) + 1) / δ < e :=
    hj.trans_le (by exact_mod_cast (show j ≤ e by unfold e; omega))
  rw [div_lt_iff₀ hd] at hh
  have hr : 1 ≤ c.R := by have := c.r8; omega
  have he' : 1 ≤ e * (c.R - 1) :=
    Nat.mul_pos he (by have := c.r8; omega)
  refine ⟨e, by unfold e; omega, he, ?_⟩
  rw [spanBits, gain, bits, Nat.cast_sub he', Nat.cast_mul e, Nat.cast_sub hr]
  push_cast
  unfold δ at hh
  linarith

theorem power_growth (hm : 64 * c.M ≤ G) (hj : 16 * c.J ≤ G) (hα : α < limit c) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2 * G) ∧
      ∀ᶠ N : ℕ in atTop, (N:ℝ) ^ α ≤ ((Erdos749.box A N).card : ℝ) := by
  obtain ⟨e, he, he', ha⟩ := fits hα
  obtain ⟨p, hp, ⟨q⟩⟩ := kit he
  obtain ⟨A, hA, hc, hg⟩ := q.growth he' hm hj
  exact ⟨A, hA, hc, hg α ha⟩

lemma tuning (hG : 256 ≤ G) :
    ∃ c : Size, 64 * c.M ≤ G ∧ 16 * c.J ≤ G ∧ G ^ 2 < 4096 * (c.R + 1) := by
  obtain ⟨m, hm, hl, hu⟩ := Cascade.bracket (b := 1) (j := 8) (by decide)
    (show 2 ^ (1 * 8) ≤ G from hG)
  let c : Size := ⟨m - 6, m - 4, by omega, by omega⟩
  have he : 2 ^ m = 64 * c.M := by
    have hh := pow_add (2 : ℕ) 6 (m - 6)
    rw [show 6 + (m - 6) = m by omega] at hh
    exact hh
  have hj : c.J = 4 * c.M := by
    change 2 ^ (m - 4) = 4 * 2 ^ (m - 6)
    rw [show m - 4 = 2 + (m - 6) by omega, pow_add]
    rfl
  rw [one_mul, he] at hl
  rw [one_mul, pow_succ, he] at hu
  refine ⟨c, hl, by rw [hj]; omega, ?_⟩
  have hh := Nat.pow_lt_pow_left hu (by decide : (2 : ℕ) ≠ 0)
  rw [Size.R, hj]
  nlinarith

/-- A fixed ordered cap with an all-prefix exponent deficit quadratic
in its inverse. No constants, primes or caps depend on the cutoff. -/
theorem quadratic_deficit (hG : 256 ≤ G) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2 * G) ∧
      ∀ᶠ N : ℕ in atTop,
        (N:ℝ) ^ (1 / 2 - 4096 / (G:ℝ) ^ 2) ≤ ((Erdos749.box A N).card : ℝ) := by
  obtain ⟨c, hm, hj, h⟩ := tuning hG
  apply power_growth hm hj
  rw [limit, sub_lt_sub_iff_left, div_lt_div_iff₀ (by positivity) (by
    have : 0 < G := by omega
    positivity), one_mul]
  exact_mod_cast h

end Erdos749.Orchard
