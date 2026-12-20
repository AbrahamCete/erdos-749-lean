import Erdos749.TimberStrip

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Timber
open Trellis Harbor Splice

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}

lemma eventually_poly (d A : ℕ) :
    ∀ᶠ n : ℕ in atTop, A * n^d ≤ 2^n := by
  have ht := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) d
    (by norm_num : (1:ℝ) < 2)).def (by positivity : 0 < 1/((A:ℝ)+1))
  filter_upwards [ht] with n hn
  simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^d),
    abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^n), one_div, inv_mul_eq_div] at hn
  have hh := (le_div_iff₀ (by positivity)).mp hn
  exact_mod_cast (show (A:ℝ)*n^d ≤ 2^n by nlinarith [show 0 ≤ (n:ℝ)^d by positivity])

lemma div_high (h : 0 < m) : Tendsto (fun n : ℕ => n/m) atTop atTop := by
  apply tendsto_atTop.2
  intro j
  filter_upwards [eventually_ge_atTop (j*m)] with n hn
  exact (Nat.le_div_iff_mul_le h).mpr hn

lemma eventually_step (d A : ℕ) (h : 0 < m) :
    ∀ᶠ n : ℕ in atTop, A*(n+1)^d ≤ 2^(n/m) := by
  filter_upwards [(div_high h).eventually (eventually_poly d (A*(2*m)^d)),
    eventually_ge_atTop m] with n hn hm
  have hl := (Nat.le_div_iff_mul_le h).mpr (by simpa using hm : 1*m ≤ n)
  have he := (Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self (n/m))
  have hh : n+1 ≤ 2*m*(n/m) := by nlinarith
  apply le_trans _ hn
  rw [mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _)

lemma tiny_epoch (A : ℕ) : ∀ᶠ n : ℕ in atTop, A*(epoch n + 1) ≤ n := by
  filter_upwards [epoch_high.eventually (eventually_step 1 A (by decide : 0 < 1)),
    eventually_gt_atTop 0] with n hn hp
  rw [Nat.div_one,pow_one] at hn
  exact hn.trans (epoch_le hp)

lemma power_eventually (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, A*(band n + 25) ≤ epoch n := by
  filter_upwards [epoch_high.eventually (tiny_epoch A),
    epoch_high.eventually (eventually_ge_atTop (room 0))] with n ht hn
  exact (Nat.mul_le_mul_left _ (by have := tier_log hn; unfold band; unfold epoch at *; omega :
    band n+25 ≤ epoch (epoch n)+1)).trans ht

lemma pitch_high : Tendsto pitch atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [power_eventually 2,epoch_high.eventually (eventually_ge_atTop (2*m))]
    with n hn he
  exact (Nat.lt_two_pow_self (n := m)).le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold power; omega))

lemma slot_high : Tendsto slot atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_ge_atTop (wall m)] with n hn
  exact slot_ge hn

lemma edge_high : Tendsto edge atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [slot_high.eventually (eventually_ge_atTop (m+lag))] with n hn
  exact le_trans (by omega : m ≤ slot n-lag) (wall_id _)

end Erdos749.Timber
