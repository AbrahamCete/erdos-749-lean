import Erdos749.PulseExponent

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Pulse

/-! Natural logarithms throughout. The coefficient is about 0.720680,
while the exact fixed-m formula is slightly better. -/

variable {m g : ℕ}

def constant : ℝ := 3 * (Real.log 2)^2 / 2

lemma logs : 0 < Real.log 2 ∧ Real.log 2 < 1 :=
  ⟨Real.log_pos (by norm_num),by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2) (by norm_num)]⟩

lemma threshold (hm : 1 ≤ m) :
    2 ≤ (1+Real.log 2/((m:ℝ)-Real.log 2))^m := by
  have hh : (1:ℝ) ≤ m := by exact_mod_cast hm
  have ht := logs
  have h₁ : 0 < (m:ℝ)-Real.log 2 := by linarith
  have h₂ : 0 < 1+Real.log 2/((m:ℝ)-Real.log 2) :=
    add_pos (by norm_num) (div_pos ht.1 h₁)
  apply (Real.log_le_log_iff (by norm_num : (0:ℝ) < 2) (pow_pos h₂ _)).mp
  rw [Real.log_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos h₂)
    (Nat.cast_nonneg _))
  have he : 1+Real.log 2/((m:ℝ)-Real.log 2) = m/((m:ℝ)-Real.log 2) := by
    field_simp; ring
  rw [he,inv_div]
  have hm' : (0:ℝ) < m := by linarith
  exact le_of_eq (by field_simp; ring)

lemma base (hg : 8 ≤ g) :
    0 < Real.log (g:ℝ) - Real.log 2 ∧ constant/((g:ℝ)*(Real.log g-Real.log 2)) < 1/2 := by
  have hg' : (8:ℝ) ≤ g := by exact_mod_cast hg
  have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 8) hg'
  rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow] at hlog
  norm_num at hlog
  have hl := logs.1
  have hi := logs.2
  have hh : 0 < Real.log (g:ℝ) - Real.log 2 := by linarith
  have hg₀ : (0:ℝ) < g := by linarith
  refine ⟨hh,(div_lt_iff₀ (mul_pos hg₀ hh)).mpr ?_⟩
  unfold constant
  nlinarith [mul_le_mul_of_nonneg_right hg' hh.le]

lemma exp_room (hg : 8 ≤ g) (ht : g < 2^m) :
    1/2 - constant/((g:ℝ)*(Real.log g-Real.log 2)) <
      1/2 - 3*(Real.log 2/((m:ℝ)-Real.log 2))/(2*g) := by
  have hg' : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hl := Real.log_lt_log hg' (show (g:ℝ) < 2^m by exact_mod_cast ht)
  rw [Real.log_pow] at hl
  have hh := logs
  have hz := (base hg).1
  have hm : Real.log g-Real.log 2 < Real.log 2*((m:ℝ)-Real.log 2) := by
    nlinarith [mul_lt_mul_of_pos_left hh.2 hh.1]
  have hm' : 0 < (m:ℝ)-Real.log 2 :=
    pos_of_mul_pos_right (hz.trans hm) hh.1.le
  apply sub_lt_sub_left
  unfold constant
  field_simp
  nlinarith [mul_lt_mul_of_pos_left hm hh.1]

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
  exact tuned hm (by omega) ht (div_nonneg logs.1.le (by linarith [logs.2]))
    (threshold hm) (sub_nonneg.mpr (base hg).2.le)
    (exp_room hg (Nat.lt_pow_succ_log_self (by decide : 1 < 2) g))

end Erdos749.Pulse
