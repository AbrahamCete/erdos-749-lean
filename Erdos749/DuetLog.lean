import Erdos749.DuetExponent

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Duet

open Erdos749.Pulse (logs)

variable {m g : ℕ}

theorem beats_pulse (hm : 2 ≤ m) (hg : 0 < g) :
    Pulse.exponent m g < exponent m g := by
  have a : (2:ℝ) ≤ m := by exact_mod_cast hm
  let z := 1/(m:ℝ)
  have hz : 0 < z := by unfold z; exact div_pos one_pos (by linarith)
  have hs : z < 1 := (div_lt_iff₀ (by linarith : 0 < (m:ℝ))).mpr (by linarith)
  have h₁ : 1 < (2:ℝ)^z := Real.one_lt_rpow (by norm_num) hz
  have h₂ : (2:ℝ)^z < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hs
  have he : (4:ℝ)^z = ((2:ℝ)^z)^2 := by
    rw [show (4:ℝ) = 2*2 by norm_num,Real.mul_rpow (by norm_num) (by norm_num),sq]
  apply sub_lt_sub_left
  apply div_lt_div_of_pos_right _ (by positivity)
  change (4:ℝ)^z-1 < 3*((2:ℝ)^z-1)
  nlinarith

lemma log4 : Real.log 4 = 2*Real.log 2 := by
  rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num),two_mul]

lemma threshold (hm : 2 ≤ m) :
    loss m ≤ Real.log 4/((m:ℝ)-Real.log 4) := by
  have hh : (2:ℝ) ≤ m := by exact_mod_cast hm
  have ht := logs
  have h₁ : 0 < (m:ℝ)-Real.log 4 := by linarith [log4]
  have h₂ : 0 < 1+Real.log 4/((m:ℝ)-Real.log 4) :=
    add_pos (by norm_num) (div_pos (by linarith [log4]) h₁)
  apply le_loss (by omega) (div_nonneg (by linarith [log4]) h₁.le)
  apply (Real.log_le_log_iff (by norm_num : (0:ℝ) < 4) (pow_pos h₂ _)).mp
  rw [Real.log_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos h₂)
    (Nat.cast_nonneg _))
  have he : 1+Real.log 4/((m:ℝ)-Real.log 4) = m/((m:ℝ)-Real.log 4) := by
    field_simp; ring
  rw [he,inv_div]
  have hm' : (0:ℝ) < m := by linarith
  exact le_of_eq (by field_simp; ring)

lemma base (hg : 8 ≤ g) : 0 < Real.log (g:ℝ) - Real.log 4 ∧
    (Real.log 2)^2 / ((g:ℝ)*(Real.log g-Real.log 4)) < 1/2 := by
  have hg' : (8:ℝ) ≤ g := by exact_mod_cast hg
  have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 8) hg'
  rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow] at hlog
  norm_num at hlog
  have hl := logs.1
  have hi := logs.2
  have hh : 0 < Real.log (g:ℝ) - Real.log 4 := by linarith [log4]
  have hg₀ : (0:ℝ) < g := by linarith
  refine ⟨hh,(div_lt_iff₀ (mul_pos hg₀ hh)).mpr ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right hg' hh.le,log4]

lemma room (hg : 8 ≤ g) (ht : g < 2^m) :
    1/2 - (Real.log 2)^2/((g:ℝ)*(Real.log g-Real.log 4)) < exponent m g := by
  have hg' : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hl := Real.log_lt_log hg' (show (g:ℝ) < 2^m by exact_mod_cast ht)
  rw [Real.log_pow] at hl
  have hh := logs
  have hz := (base hg).1
  have hm : Real.log g-Real.log 4 < Real.log 2*((m:ℝ)-Real.log 4) := by
    nlinarith [mul_lt_mul_of_pos_left hh.2 (by linarith [log4] : 0 < Real.log 4)]
  have hm' : 0 < (m:ℝ)-Real.log 4 :=
    pos_of_mul_pos_right (hz.trans hm) hh.1.le
  have hu : 2 ≤ m := by
    by_contra! h
    have := ht.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) h.le)
    norm_num at this
    omega
  apply sub_lt_sub_left
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right (threshold hu) (by positivity))
  field_simp
  nlinarith [mul_lt_mul_of_pos_left hm hh.1,log4]

/-- Every fixed cap parameter g ≥ 8. The numerator is about 0.480453.
The set is chosen only once, not afresh at each scale. -/
theorem logarithmic (hg : 8 ≤ g) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2*g) ∧
      ∀ᶠ N : ℕ in atTop,
        (N:ℝ)^(1/2-(Real.log 2)^2/((g:ℝ)*Real.log ((g:ℝ)/4))) ≤
          ((Erdos749.box A N).card : ℝ) := by
  have hg' : (0:ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  simp only [Real.log_div hg'.ne' (by norm_num : (4:ℝ) ≠ 0)]
  let m := Nat.log 2 g + 1
  have hm : 1 ≤ m := by unfold m; omega
  have ht : 2^m ≤ 2*g := by
    rw [show m = Nat.log 2 g + 1 from rfl, pow_succ,mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ (by omega))
  exact power_growth hm (by omega) ht (sub_nonneg.mpr (base hg).2.le)
    (room hg (Nat.lt_pow_succ_log_self (by decide : 1 < 2) g))

end Erdos749.Duet
