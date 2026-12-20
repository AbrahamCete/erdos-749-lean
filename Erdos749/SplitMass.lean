import Erdos749.SplitClock

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Split

variable {k l : ℕ} {s t : ℝ} {on : ℕ → Prop}

lemma late (hk : start ≤ k) : (16384:ℝ) ≤ k := by exact_mod_cast hk

lemma Rate.large (a : Rate s t) (hk : start ≤ k) :
    128*k ≤ bits t k ∧ bits t k+64*k = ⌊t*(k:ℝ)^2⌋₊ := by
  have hh : 128*k+64*k ≤ ⌊t*(k:ℝ)^2⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith only [mul_le_mul_of_nonneg_right (late hk) (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_right a.low.le (sq_nonneg (k:ℝ)),Nat.cast_nonneg (α := ℝ) k]
  unfold bits
  omega

lemma Rate.upper (a : Rate s t) (hk : start ≤ k) :
    (bits t k:ℝ)+64*k ≤ t*(k:ℝ)^2 := by
  have hp : 0 ≤ t := by linarith [a.low]
  have he := Nat.floor_le (by positivity : 0 ≤ t*(k:ℝ)^2)
  rw [← (a.large hk).2] at he
  push_cast at he
  exact he

lemma Rate.lower (a : Rate s t) (hk : start ≤ k) :
    t*(k:ℝ)^2 < (bits t k:ℝ)+64*k+1 := by
  have he := Nat.lt_floor_add_one (t*(k:ℝ)^2)
  rw [← (a.large hk).2] at he
  push_cast at he
  exact he

lemma Rate.small (a : Rate s t) (hk : start ≤ k) : bits t k < k^2 := by
  have he : (bits t k:ℝ) < (k:ℝ)^2 := by
    linarith only [a.upper hk,late hk,sq_nonneg (k:ℝ),
      mul_le_mul_of_nonneg_right a.high.le (sq_nonneg (k:ℝ))]
  exact_mod_cast he

lemma Rate.separated (a : Rate s t) (hl : start ≤ l) (hkl : l < k) :
    bits t l + k/8 < bits t k := by
  have hk := hl.trans hkl.le
  have hh : (l:ℝ)+1 ≤ k := by exact_mod_cast hkl
  have hi : ((k/8:ℕ):ℝ)*8 ≤ k := by exact_mod_cast Nat.div_mul_le_self k 8
  have he : (bits t l:ℝ)+((k/8:ℕ):ℝ) < bits t k := by
    have hc : (k:ℝ)^2-(l:ℝ)^2 ≥ ((k:ℝ)-l)*k := by
      nlinarith only [mul_nonneg (by linarith : 0 ≤ (k:ℝ)-l) (Nat.cast_nonneg (α := ℝ) l)]
    have hz : (k:ℝ)^2-(l:ℝ)^2 ≥ 0 := by
      nlinarith only [hc,mul_nonneg (by linarith : 0 ≤ (k:ℝ)-l) (Nat.cast_nonneg (α := ℝ) k)]
    linarith only [a.lower hk,a.upper hl,hi,hc,late hk,
      mul_le_mul_of_nonneg_right a.low.le hz,
      mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left (late hk) (by linarith : 0 ≤ (k:ℝ)-l)]
  exact_mod_cast he

lemma Rate.precision (a : Rate s t) (hs : Tuned on s) (hk : start ≤ k) :
    1+bits t k+bits t k < clock on k := by
  have he : 1+(bits t k:ℝ)+bits t k < clock on k := by
    linarith only [a.upper hk,late hk,(hs k).1,
      mul_le_mul_of_nonneg_right a.margin (sq_nonneg (k:ℝ))]
  exact_mod_cast he

def roof (t : ℝ) (k) := 2^bits t k

lemma Rate.roof_lt (a : Rate s t) (hs : Tuned on s) (hk : start ≤ k) :
    roof t k < res on k := by
  apply Nat.pow_lt_pow_right (by norm_num : 1 < 2)
  have := a.precision hs hk
  omega

lemma tiny (hk : start ≤ k) : k^2+1 ≤ 2^(k/16) := by
  have hs : start = 16384 := rfl
  have hh := Shear.sq_two (k/32) (by omega)
  calc
    _ ≤ (2:ℕ)^11*((k/32)^2+1) := by
      norm_num
      nlinarith [show k ≤ 32*(k/32)+31 by omega, show 32 ≤ k/32 by omega,
        mul_nonneg (show 0 ≤ k/32-32 by omega) (Nat.zero_le (k/32))]
    _ ≤ (2:ℕ)^11*2^(k/32) := Nat.mul_le_mul_left _ hh
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

end Erdos749.Split
