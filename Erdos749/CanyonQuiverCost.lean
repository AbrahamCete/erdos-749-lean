import Erdos749.CanyonQuiver

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Canyon
open Trellis Reef
open Real (exp log)


variable {a b c d h i j k l m n p r s t u v w B D E K L P Q R M N : ℕ}

variable {C : ℕ}

def share (k n d : ℕ) := (4*(k+1))*n*d

lemma share_pos (hn : 4 ≤ n) (hd : 1 ≤ d) (k : ℕ) : 1 ≤ share k n d :=
  Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hd

lemma share_log (M : ℕ) (h : M ≤ ((16^d)^n)^k) :
    log ((M:ℝ) * Fintype.card Unit * ((16^d)^n)) ≤ 4*((k+1:ℝ)*n*d) := by
  by_cases hm : M = 0
  · simp [hm]; positivity
  have hh : ((M:ℝ)*Fintype.card Unit*((16^d)^n)) ≤ ((16^d)^n)^(k+1) := by
    rw [Fintype.card_unit,Nat.cast_one,mul_one,pow_succ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
  have he : log 16 ≤ 4 := by
    rw [show (16:ℝ) = 2^4 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  apply (Real.log_le_log (by positivity) hh).trans
  rw [Real.log_pow,Real.log_pow,Real.log_pow]
  push_cast
  calc
    _ ≤ (k+1:ℝ)*(n*(d*4)) := by gcongr
    _ = _ := by ring

lemma share_small (a : ℕ) : ∀ᶠ d : ℕ in atTop, a*d ≤ 2^(d/2) := by
  filter_upwards [Timber.eventually_poly 2 (a^2*2)] with d hd
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _)
  rw [← pow_mul]
  apply le_of_mul_le_mul_left _ (by decide : (0:ℕ) < 2)
  calc
    _ = a^2*2*d^2 := by ring
    _ ≤ 2^d := hd
    _ ≤ 2 * 2^(d/2*2) := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)

lemma quota (C n k : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∃ l, (3*C+1)*n+l ≤ d ∧
      (2^(d/2)+1:ℝ) * share k n d ≤ 2^l := by
  let a := (3*C+1)*n
  filter_upwards [eventually_ge_atTop a,share_small (2^a*2*((4*(k+1))*n))] with d hd he
  refine ⟨d-a,by unfold a at *;omega,?_⟩
  have hh : (2^(d/2)+1) * share k n d ≤ 2^(d-a) := by
    apply le_of_mul_le_mul_left _ (pow_pos (by decide : (0:ℕ)<2) a)
    rw [← pow_add,Nat.add_sub_of_le hd]
    calc
      _ ≤ 2^a*(2^(d/2)*2 * share k n d) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by have := Nat.two_pow_pos (d/2);omega))
      _ = 2^(d/2) * (2^a*2*((4*(k+1))*n)*d) := by unfold share;ring
      _ ≤ 2^(d/2)*2^(d/2) := Nat.mul_le_mul_left _ he
      _ ≤ 2^d := by rw [← pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast hh

end Erdos749.Canyon
