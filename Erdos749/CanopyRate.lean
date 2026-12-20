import Erdos749.CanopyGrowth

open Finset Real Filter AdditiveCombinatorics Erdos749.Orchard
open scoped Classical Topology
noncomputable section
namespace Erdos749.Canopy

variable {c : Config} {S T : Shell c} {d b a i j k m n r s : ℕ} {l u v : Leaf}

def standard (i : ℕ) (hi : 5 ≤ i) : Config :=
  ⟨2^i, 2^i, Nat.pow_le_pow_right (by decide : 0 < 2) hi,
    ⟨_,rfl⟩, Nat.succ_le_of_lt (by positivity)⟩

lemma standard_cap (hi : 5 ≤ i) : (standard i hi).cap ≤ 2^(21*2^i) := by
  have hh : 32 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  have := Nat.lt_two_pow_self (n := i)
  unfold Config.cap Config.prefixBound Config.trials Config.leaves
  simp only [standard]
  rw [show (128:ℕ) = 2^7 from rfl, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma tune (h : 2^(21*2^k) ≤ n) :
    ∃ i ≥ k, 2^(21*2^i) ≤ n ∧ n < 2^(42*2^i) := by
  let P (j : ℕ) := 2^(21*2^j) ≤ n
  let i := Nat.findGreatest P (n+1)
  have excess (j : ℕ) (hj : P j) : j < n := by
    have := Nat.lt_two_pow_self (n := j)
    have := Nat.lt_two_pow_self (n := 21*2^j)
    unfold P at hj
    omega
  have hk' : k < n := excess k h
  have hi : P i := Nat.findGreatest_spec (P := P) (n := n+1) (by omega : k ≤ n+1) h
  have hb : i < n := excess i hi
  refine ⟨i, Nat.le_findGreatest (by omega) h, hi, ?_⟩
  have hn := Nat.findGreatest_is_greatest (P := P) (n := n+1) (Nat.lt_succ_self i) (by omega)
  unfold P at hn
  rw [pow_succ 2 i, show 21*(2^i*2) = 42*2^i by ring] at hn
  exact lt_of_not_ge hn

/-- An explicit family with a superpolynomial gain over inverse-cap deficits. -/
theorem sharp_scale (hi : 5 ≤ i) (hn : 2^(21*2^i) ≤ n) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2*n) ∧
      ∀ᶠ N : ℕ in atTop, (N:ℝ)^(1/2 - 1/(2:ℝ)^(i*2^i)) ≤
        ((Erdos749.box A N).card : ℝ) := by
  apply power_growth ((standard_cap hi).trans hn)
  have he : (standard i hi).R = 2^(i*2^i) := by rw [pow_mul]; rfl
  rw [rate, he, sub_lt_sub_iff_left]
  push_cast
  apply one_div_lt_one_div_of_lt (by positivity)
  have hh : 0 < (2:ℝ)^(i*2^i) := by positivity
  linarith

theorem explicit (hr : 0 < r) (hn : 2^(21*2^(42*r)) ≤ n) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2*n) ∧
      ∀ᶠ N : ℕ in atTop, (N:ℝ)^(1/2 - 1/(n:ℝ)^r) ≤
        ((Erdos749.box A N).card : ℝ) := by
  obtain ⟨i, hi, hl, hu⟩ := tune hn
  have h5 : 5 ≤ i := by omega
  apply power_growth ((standard_cap h5).trans hl)
  have he : (standard i h5).R = 2^(i*2^i) := by rw [pow_mul]; rfl
  have hh : n^r ≤ (standard i h5).R := by
    rw [he]
    apply (Nat.pow_le_pow_left hu.le r).trans
    rw [← pow_mul, mul_right_comm 42]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hi)
  have hp := lt_of_lt_of_le (by positivity : 0 < 2^(21*2^i)) hl
  rw [rate, sub_lt_sub_iff_left]
  apply one_div_lt_one_div_of_lt (by positivity)
  have hx : (n:ℝ)^r ≤ (standard i h5).R := by exact_mod_cast hh
  have : 0 ≤ ((standard i h5).R:ℝ) := by positivity
  linarith

/-- For every fixed positive power r, the deficit g^(-r) is available
for *every* sufficiently large fixed unordered cap g. -/
theorem superpolynomial (r : ℕ) (hr : 0 < r) :
    ∀ᶠ g : ℕ in atTop, ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2*g) ∧
      ∀ᶠ N : ℕ in atTop, (N:ℝ)^(1/2 - 1/(g:ℝ)^r) ≤
        ((Erdos749.box A N).card : ℝ) :=
  (eventually_ge_atTop _).mono fun _ h => explicit hr h

lemma logscale (hi : 12 ≤ i) (hn : 1 < n) (hu : n < 2^(42*2^i)) :
    (n:ℝ)^(log (log n)/64) ≤ (2:ℝ)^(i*2^i) := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hp := Real.log_pos hn'
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have he : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hi' : 12 ≤ (i:ℝ) := by exact_mod_cast hi
  have hh : log n ≤ (42 * (2:ℝ)^i)*log 2 := by
    have hu' : (n:ℝ) < 2^(42*2^i) := by exact_mod_cast hu
    have hx := Real.log_lt_log (by linarith) hu'
    rw [Real.log_pow] at hx
    push_cast at hx
    exact hx.le
  have hx : log (log n) ≤ (i:ℝ) + 6 := by
    have h1 : log n ≤ 2^(i+6) := by
      apply hh.trans
      rw [pow_add]
      exact (mul_le_of_le_one_right (by positivity) he).trans (by
        rw [mul_comm (42:ℝ)]; gcongr; norm_num)
    have h2 := Real.log_le_log hp h1
    rw [Real.log_pow] at h2
    push_cast at h2
    exact h2.trans (mul_le_of_le_one_right (by positivity) he)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_rpow (by positivity), Real.log_pow]
  push_cast
  calc
    _ ≤ (((i:ℝ)+6)/64) * ((42*2^i)*log 2) := by gcongr
    _ = ((((i:ℝ)+6)/64)*42) * (2^i * log 2) := by ring
    _ ≤ i * (2^i * log 2) := by gcongr; linarith
    _ = _ := by ring

/-- Completely explicit natural-log form of the all-prefix estimate. -/
theorem logarithmic (hn : 2^(21*2^12) ≤ n) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2*n) ∧
      ∀ᶠ N : ℕ in atTop, (N:ℝ)^(1/2 - 1/(n:ℝ)^(log (log n)/64)) ≤
        ((Erdos749.box A N).card : ℝ) := by
  obtain ⟨i, hi, hl, hu⟩ := tune hn
  have h5 : 5 ≤ i := by omega
  apply power_growth ((standard_cap h5).trans hl)
  have he : (standard i h5).R = 2^(i*2^i) := by rw [pow_mul]; rfl
  have hp : 1 < n :=
    (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (show 21*2^i ≠ 0 by positivity)).trans_le hl
  have hh := logscale hi hp hu
  rw [rate, he, sub_lt_sub_iff_left]
  push_cast
  apply one_div_lt_one_div_of_lt (by positivity)
  have hh' : 0 < (2:ℝ)^(i*2^i) := by positivity
  linarith

end Erdos749.Canopy
