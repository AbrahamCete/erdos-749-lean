import Erdos749.TrioExponent

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trio

open Erdos749.Pulse (logs)

variable {m g : ℕ}

theorem beats_duet (hm : 0 < m) (hg : 0 < g) :
    Duet.exponent m g < exponent m g := by
  let z := 1/(m:ℝ)
  have hz : 0 < z := by unfold z; positivity
  have h₁ : 1 < (2:ℝ)^z := Real.one_lt_rpow (by norm_num) hz
  have he : (4:ℝ)^z = ((2:ℝ)^z)^2 := by
    rw [show (4:ℝ) = 2*2 by norm_num,Real.mul_rpow (by norm_num) (by norm_num),sq]
  apply sub_lt_sub_left
  change 7*((2:ℝ)^z-1)/(8*g) < ((4:ℝ)^z-1)/(2*g)
  field_simp
  nlinarith

def constant : ℝ := 7 * (Real.log 2)^2 / 8

theorem logarithmic (hg : 8 ≤ g) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2*g) ∧
      ∀ᶠ N : ℕ in atTop,
        (N:ℝ)^(1/2-constant/((g:ℝ)*Real.log ((g:ℝ)/2))) ≤ ((Erdos749.box A N).card : ℝ) := by
  have hg' : (0:ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  simp only [Real.log_div hg'.ne' (by norm_num : (2:ℝ) ≠ 0)]
  let m := Nat.log 2 g + 1
  have hm : 1 ≤ m := by unfold m; omega
  have hs : (1:ℝ) ≤ m := by exact_mod_cast hm
  have ht : 2^m ≤ 2*g := by
    rw [show m = Nat.log 2 g + 1 from rfl, pow_succ,mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ (by omega))
  have hl := le_loss hm (div_nonneg logs.1.le (by linarith [logs.2])) (Pulse.threshold hm)
  have hb : constant/((g:ℝ)*(Real.log g-Real.log 2)) =
      (7/12)*(Pulse.constant/((g:ℝ)*(Real.log g-Real.log 2))) := by
    unfold Pulse.constant constant
    ring
  apply power_growth hm (by omega) ht
  · rw [hb]
    linarith [(Pulse.base hg).2]
  · have hh := Pulse.exp_room hg (show g < 2^m from Nat.lt_pow_succ_log_self (by decide : 1 < 2) g)
    have h₁ := div_le_div_of_nonneg_right hl (show 0 ≤ (g:ℝ) by positivity)
    rw [show 3*(Real.log 2/((m:ℝ)-Real.log 2))/(2*g) =
      3/2*(Real.log 2/((m:ℝ)-Real.log 2)/g) by ring] at hh
    rw [hb,exponent,show 7*loss m/(8*g) = 7/8*(loss m/g) by ring]
    linarith

end Erdos749.Trio
