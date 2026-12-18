import Erdos749.MixedGame

open Finset Real Erdos749.Packets Erdos749.Janson
open scoped Classical
noncomputable section
namespace Erdos749.Mixed

/-!
Explicit asymptotic comparison. Use the actual gap parameter L,
not a rounded or a prime-restricted subsequence of scales.
-/

variable {P k K u L : ℕ}

def orderScale (P L : ℕ) :=
  log ((L*P : ℕ) : ℝ) / log ((L:ℝ)*log (P:ℝ))

lemma log_large (hk : 256 ≤ k) (hp : 4*k^(20*k) ≤ P) :
    (k:ℝ) ≤ log P := by
  have hk' : (256:ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0:ℝ) < k := by linarith
  have hk₂ : (1:ℝ)/2 ≤ log k := by
    have hh := log_le_sub_one_of_pos (inv_pos.mpr hk₀)
    rw [log_inv] at hh
    have ht : (k:ℝ)⁻¹ ≤ 1/2 := by rw [← one_div]; gcongr; linarith
    linarith
  have he : (k:ℝ)^(20*k) ≤ P := by exact_mod_cast (by omega : k^(20*k) ≤ P)
  have ht := log_le_log (by positivity) he
  rw [log_pow] at ht
  push_cast at ht
  nlinarith

lemma log_ratio_bounds (hk : 256 ≤ k) (hu : 0 < u) (hp : 4*k^(20*k) ≤ P)
    (hp' : P ≤ (k*u)^(64*k)) (hv : u^2 ≤ L) (hw : L ≤ 4*u^2) :
    1 ≤ orderScale P L ∧ orderScale P L ≤ 68*k := by
  have hk₀ : 0 < k := by omega
  have hp₀ : 0 < P := by
    have := (by positivity : 0 < k^(20*k)); omega
  have hu' := (Nat.le_self_pow (by decide) u).trans hv
  have hL : 0 < L := hu.trans_le hu'
  have hku : 1 < k*u := by have := Nat.le_mul_of_pos_right k hu; omega
  have h₁ : (↑(k*u:ℕ) : ℝ) ≤ (L:ℝ)*log P := by
    rw [Nat.cast_mul,mul_comm]
    exact mul_le_mul (Nat.cast_le.mpr hu') (log_large hk hp) (by positivity) (by positivity)
  have h₂ := log_le_log (by positivity) h₁
  have h₃ : 0 < log ((k*u:ℕ) : ℝ) := log_pos (by exact_mod_cast hku)
  have h₄ : (↑(L*P:ℕ) : ℝ) ≤ (↑(k*u:ℕ) : ℝ)^(68*k) := by
    exact_mod_cast enlarged_scale hp' hk hu hw
  have h₅ := log_le_log (by positivity) h₄
  rw [log_pow,Nat.cast_mul (m := 68),Nat.cast_ofNat] at h₅
  unfold orderScale
  rw [le_div_iff₀ (h₃.trans_le h₂),div_le_iff₀ (h₃.trans_le h₂),one_mul]
  constructor
  · rw [Nat.cast_mul]
    exact log_le_log ((by positivity : (0:ℝ)<↑(k*u:ℕ)).trans_le h₁)
      (mul_le_mul_of_nonneg_left (log_le_self (by positivity)) (by positivity))
  · exact h₅.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))

theorem calibrated.order (h : calibrated P u k) (hv : u^2 ≤ L) (hw : L ≤ 4*u^2) :
    4*k ≤ orderScale P L ∧ orderScale P L ≤ 68*k := by
  have hk := h.hk
  have hu := h.hu
  have hk₀ : 0 < k := by omega
  have hku := Nat.le_mul_of_pos_right k hu
  have h₀ : 4*k^(20*k) ≤ P :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hku _)).trans h.lo
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hv
  have h₁ := (log_ratio_bounds hk hu h₀ h.hi hv hw).2
  have h₂ : (L:ℝ) * log P ≤ (↑(k*u:ℕ) : ℝ)^5 := by
    have h₃ : (P:ℝ) ≤ (↑(k*u:ℕ) : ℝ)^(64*k) := by exact_mod_cast h.hi
    have hp : 0 < P := hk₀.trans_le h.big
    have h₄ := log_le_log (by positivity) h₃
    rw [log_pow,Nat.cast_mul (m := 64),Nat.cast_ofNat] at h₄
    have h₅ : (L:ℝ) ≤ (↑(k*u:ℕ) : ℝ)^2 := by
      exact_mod_cast hw.trans (by rw [mul_pow]; exact Nat.mul_le_mul_right _ (by nlinarith) :
        4*u^2 ≤ (k*u)^2)
    have h₆ : (k:ℝ) ≤ ↑(k*u:ℕ) := Nat.cast_le.mpr hku
    have h₇ : (64:ℝ) ≤ ↑(k*u:ℕ) := by exact_mod_cast (by omega : 64 ≤ k*u)
    calc
      _ ≤ (↑(k*u:ℕ) : ℝ)^2 * (↑(k*u:ℕ) * ↑(k*u:ℕ) * ↑(k*u:ℕ)) := by
        refine mul_le_mul h₅ (h₄.trans ?_) (by have := log_large hk h₀; positivity) (by positivity)
        exact mul_le_mul (mul_le_mul h₇ h₆ (by positivity) (by positivity))
          (log_le_self (by positivity)) (log_nonneg (by linarith)) (by positivity)
      _ = _ := by ring
  have h₃ : (1:ℝ) < (L:ℝ) * log P := by
    have hk' : (256:ℝ) ≤ k := by exact_mod_cast hk
    have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
    nlinarith [log_large hk h₀]
  have h₄ := log_le_log (by linarith) h₂
  rw [log_pow,Nat.cast_ofNat] at h₄
  have h₅ : (↑(k*u:ℕ) : ℝ)^(20*k) ≤ ↑(L*P:ℕ) := by
    have hh := h.lo
    exact_mod_cast (by omega : (k*u)^(20*k) ≤ P).trans (Nat.le_mul_of_pos_left _ hL)
  have h₆ := log_le_log (by positivity) h₅
  rw [log_pow,Nat.cast_mul (m := 20),Nat.cast_ofNat] at h₆
  refine ⟨(le_div_iff₀ (log_pos h₃)).mpr ?_,h₁⟩
  exact (mul_le_mul_of_nonneg_left h₄ (by positivity : (0:ℝ) ≤ 4*k)).trans
    ((le_of_eq (by ring)).trans h₆)

end Erdos749.Mixed
