import Erdos749.Angular
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Bertrand

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Shear

/-!
Scale arithmetic for a two-representation sequence. The choice of γ
balances the projected triple count against the size of one large shell.
-/

def γ : ℝ := √6 - 2
def bits (k : ℕ) := ⌊γ*(k:ℝ)^2⌋₊ - 40*k
def roof (k : ℕ) := 2^bits k
def quota (k : ℕ) := 2^(bits k-10*k)
def keep (k : ℕ) := 2^(bits k-9*k)
def radix (i : ℕ) := 2^(2*i+1)
def res (k : ℕ) := 2^(k^2)
def base (k : ℕ) := 2^(k^2+4*k)

theorem gamma_eq : γ^2 + 4*γ = 2 := by
  unfold γ
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]

lemma gamma_bounds : 2/5 < γ ∧ γ < 1/2 := by
  unfold γ
  have he := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  have := Real.sqrt_nonneg 6
  constructor <;> nlinarith

lemma gamma_pos : 0 < γ := by linarith [gamma_bounds]

lemma sq_two (k : ℕ) (h : 8 ≤ k) : k^2 + 1 ≤ 2^k := by
  induction k, h using Nat.le_induction with
  | base => norm_num
  | succ k h ih =>
    rw [pow_succ (2:ℕ) k]
    nlinarith

lemma bits_large {k : ℕ} (h : 256 ≤ k) :
    10*k ≤ bits k ∧ bits k + 40*k = ⌊γ*(k:ℝ)^2⌋₊ := by
  have hk : (256:ℝ) ≤ k := by exact_mod_cast h
  have hh : (50:ℝ)*k ≤ (⌊γ*(k:ℝ)^2⌋₊ : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_right gamma_bounds.1.le (sq_nonneg (k:ℝ)),
      Nat.lt_floor_add_one (γ*(k:ℝ)^2)]
  have he : 50*k ≤ ⌊γ*(k:ℝ)^2⌋₊ := by exact_mod_cast hh
  unfold bits
  omega

lemma bits_upper {k : ℕ} (h : 256 ≤ k) :
    (bits k:ℝ) + 40*k ≤ γ*(k:ℝ)^2 := by
  have hp := gamma_pos
  exact le_trans (le_of_eq (by exact_mod_cast (bits_large h).2 :
    (bits k:ℝ) + 40*k = (⌊γ*(k:ℝ)^2⌋₊ : ℝ))) (Nat.floor_le (by positivity))

lemma bits_small {k : ℕ} (h : 256 ≤ k) : bits k < k^2 := by
  have hk : (256:ℝ) ≤ k := by exact_mod_cast h
  have hh : (bits k:ℝ) < (k:ℝ)^2 := by
    nlinarith [bits_upper h, mul_le_mul_of_nonneg_right gamma_bounds.2.le (sq_nonneg (k:ℝ))]
  exact_mod_cast hh

lemma roof_lt {k : ℕ} (h : 256 ≤ k) : roof k < res k :=
  Nat.pow_lt_pow_right (by norm_num) (bits_small h)

lemma res_step (i) : res (i+1) = radix i * res i := by
  unfold res radix
  rw [← pow_add]; ring_nf

lemma base_step (i) : base (i+1) = base i * (16 * radix i) := by
  unfold base radix
  rw [show (16:ℕ) = 2^4 by norm_num,← pow_add,← pow_add]; ring_nf

lemma radix_pos (i) : 0 < radix i := by unfold radix; positivity
lemma res_pos (k) : 0 < res k := by unfold res; positivity
lemma base_pos (k) : 0 < base k := by unfold base; positivity
lemma quota_pos (k) : 0 < quota k := by unfold quota; positivity

lemma radix_mono : Monotone radix :=
  fun _ _ h => Nat.pow_le_pow_right (by norm_num) (by omega)

lemma cut {k l : ℕ} (hk : 256 ≤ k) (hl : 256 ≤ l) (h : l^2 ≤ 1 + bits k + bits l) :
    (1-γ)*(l:ℝ)^2 ≤ γ*(k:ℝ)^2 := by
  have he : (l:ℝ)^2 ≤ 1 + bits k + bits l := by exact_mod_cast h
  have hk' : (256:ℝ) ≤ k := by exact_mod_cast hk
  linarith [bits_upper hk,bits_upper hl,Nat.cast_nonneg (α := ℝ) l]

lemma balance {k l : ℕ} (hk : 256 ≤ k) (hl : 256 ≤ l) (h : l^2 ≤ 1 + bits k + bits l) :
    3*(bits k + bits l) + 8 + 6*k ≤ bits k - 10*k + 2*k^2 := by
  have he : (2*γ-2)*(k:ℝ)^2 + 3*γ*(l:ℝ)^2 ≤ 0 := by
    apply le_of_mul_le_mul_left _ (by linarith [gamma_bounds] : 0 < 1-γ)
    linarith only [mul_le_mul_of_nonneg_left (cut hk hl h)
      (by linarith [gamma_pos] : 0 ≤ 3*γ),congrArg (fun x => x*(k:ℝ)^2) gamma_eq]
  have hk' : (256:ℝ) ≤ k := by exact_mod_cast hk
  have hh : 3*((bits k:ℝ) + bits l) + 8 + 6*k + 10*k ≤ bits k + 2*(k:ℝ)^2 := by
    linarith [bits_upper hk,bits_upper hl,Nat.cast_nonneg (α := ℝ) l]
  have ht : 3*(bits k + bits l) + 8 + 6*k + 10*k ≤ bits k + 2*k^2 := by exact_mod_cast hh
  omega

theorem scale_budget {k l : ℕ} (hk : 256 ≤ k) (hl : 256 ≤ l)
    (h : res l ≤ 2*roof k*roof l) :
    256*(roof k*roof l)^3 * 2^(6*k) ≤ quota k * (res k)^2 := by
  have hh : l^2 ≤ 1+bits k+bits l := by
    unfold res roof at h
    rw [show 2*2^bits k = 2^(1+bits k) by rw [pow_add,pow_one], ← pow_add] at h
    exact le_of_not_gt fun ht => (not_le_of_gt (Nat.pow_lt_pow_right (by norm_num) ht)) h
  unfold roof quota res
  rw [show (256:ℕ) = 2^8 by norm_num, ← pow_add (2:ℕ) (bits k),← pow_mul,
    ← pow_add, ← pow_add, ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by norm_num)
  have := balance hk hl hh
  omega

end Erdos749.Shear
