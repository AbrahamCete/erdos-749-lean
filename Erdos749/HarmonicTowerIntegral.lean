import Erdos749.HarmonicTowerSteps

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.HarmonicTower

/-! The limiting area is 1−log 2. A one-sided rectangle estimate
with an explicit endpoint correction suffices. -/

variable (m : ℕ)

def partialSum : ℕ → ℝ
  | 0 => 0
  | i+1 => partialSum i + 1/((2*m:ℝ)-i)

def harmonic := partialSum m m

variable {m} {i : ℕ}

lemma upper (hi : i ≤ m) : partialSum m i ≤ (i:ℝ)/(m+1) := by
  induction i with
  | zero => simp [partialSum]
  | succ i ih =>
    have hh : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
    have hu : 1/((2*m:ℝ)-i) ≤ 1/(m+1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [partialSum,Nat.cast_succ,add_div]
    exact add_le_add (ih (by omega)) hu

lemma harmonic_lt (m) : harmonic m < 1 := by
  apply lt_of_le_of_lt (upper le_rfl)
  rw [div_lt_iff₀ (by positivity)]
  linarith

lemma lower (hm : 1 ≤ m) (hi : i ≤ m) :
    log (2*m) - log ((2*m:ℝ)-i) ≤
      partialSum m i + (1/((2*m:ℝ)-i)-1/(2*m)) := by
  induction i with
  | zero => simp [partialSum]
  | succ i ih =>
    have h₀ : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hh : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
    have h₁ : 0 < (2*m:ℝ)-(i+1) := by linarith
    have h₂ : 0 < (2*m:ℝ)-i := by linarith
    have hl := Real.log_le_sub_one_of_pos (div_pos h₂ h₁)
    rw [Real.log_div h₂.ne' h₁.ne',
      show ((2*m:ℝ)-i)/(2*m-(i+1))-1 = 1/(2*m-(i+1)) by field_simp; ring] at hl
    rw [partialSum,Nat.cast_succ]
    linarith only [ih (by omega),hl]

lemma log_le (hm : 1 ≤ m) : log 2 ≤ harmonic m + 1/(2*m) := by
  have hh := lower hm le_rfl
  have hx : (0:ℝ) < m := by exact_mod_cast hm
  rw [show (2*m:ℝ)-m=m by ring,Real.log_mul (by norm_num) hx.ne',
    show (1:ℝ)/m-1/(2*m) = 1/(2*m) by field_simp; ring] at hh
  unfold harmonic
  linarith

lemma real_cut (B : ℕ) (hi : i ≤ m) :
    (B:ℝ) * partialSum m i ≤ cut m B i := by
  induction i with
  | zero => simp [partialSum,cut]
  | succ i ih =>
    have hh : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
    have he : (B:ℝ) ≤ (2*m-i)*((B/(2*m-i)+1:ℕ):ℝ) := by
      have h := (Nat.cast_le (α := ℝ)).mpr (step_bounds B hi).1
      rwa [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat] at h
    rw [partialSum,cut,mul_add,Nat.cast_add]
    apply add_le_add (ih (by omega))
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by linarith)]
    linarith only [he]

lemma real_area (m B : ℕ) :
    (area m B m:ℝ) ≤ (B*(1-harmonic m)+2*m+2)*m := by
  have h := (area_bounds B (le_refl m)).2
  rw [show 2*m-m=m by omega] at h
  have hr := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at hr
  unfold harmonic
  linarith only [hr,mul_le_mul_of_nonneg_left (real_cut B (le_refl m))
    (show (0:ℝ) ≤ m by positivity)]

end Erdos749.HarmonicTower
