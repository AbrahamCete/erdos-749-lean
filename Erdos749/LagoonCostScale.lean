import Erdos749.LagoonColumn

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Lagoon
open Trellis (Bound mixed mem_meet meet)
open Coral
open Real (exp log)


variable {a b c d i j k l m n p r s t u v w B D E K L P Q T R M N : ℕ}

def saving (m d : ℕ) := min (m/5000) d

lemma due_scaled (m d j : ℕ) :
    due m d j * (2:ℝ)^(saving m d) ≤ 2^(j+8) := by
  rw [due,max_mul_of_nonneg _ _ (by positivity)]
  have he (k : ℕ) (hk : saving m d ≤ k) :
      (2:ℝ)^(saving m d) ≤ 2^k := pow_le_pow_right₀ (by norm_num) hk
  apply max_le
  · rw [div_mul_eq_mul_div,one_mul]
    exact (div_le_one_of_le₀ (he _ (min_le_left ..)) (by positivity)).trans
      (one_le_pow₀ (by norm_num))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (he _ (min_le_right ..)) (by positivity)

lemma savings (hm : 1 ≤ m) {D : ℝ} (hd : 0 < D)
    (hu : D * (2 : ℝ)^k ≤ Real.sqrt m) :
    D ≤ m ∧ (log m + k) ≤ 2*Beacon.tilt m D := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp := zero_lt_one.trans_le hm'
  have he : D ≤ Real.sqrt m := (le_mul_of_one_le_right hd.le (one_le_pow₀ (by norm_num))).trans hu
  have he' : Real.sqrt m * (2:ℝ)^k ≤ (m : ℝ) / D := by
    rw [le_div_iff₀ hd,show Real.sqrt m * (2:ℝ)^k * D = D * 2^k * Real.sqrt m by ring]
    exact (mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hp.le)
  have hc := Real.log_le_log (by positivity)
    (he'.trans (by linarith : (m:ℝ)/D ≤ 2+m/D))
  rw [Real.log_mul (by positivity) (by positivity),Real.log_sqrt hp.le,Real.log_pow] at hc
  refine ⟨he.trans ((Real.sqrt_le_iff).mpr ⟨hp.le,by nlinarith⟩),?_⟩
  have hk := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ log 2 by
    linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) k)
  unfold Beacon.tilt
  linarith

lemma profiles {J : Type} [Fintype J] [NeZero R] (hm : 2 ≤ m)
    (hl : Fintype.card J ≤ 2^m) (hv : R ≤ 4^(m+1)) :
    log (Fintype.card (J × ZMod (R*R) × Bool)) ≤ 8*m := by
  rcases isEmpty_or_nonempty J with hj|hj
  · simp
  have H : Fintype.card (J × ZMod (R*R) × Bool) ≤ 2^(8*m) := by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,ZMod.card]
    refine (Nat.mul_le_mul hl (Nat.mul_le_mul_right _ (Nat.mul_le_mul hv hv))).trans ?_
    rw [show (4:ℕ) = 2^2 from rfl,←pow_mul,←pow_add,←pow_succ,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have H' : (Fintype.card (J × ZMod (R*R) × Bool) : ℝ) ≤ 2^(8*m) := by exact_mod_cast H
  apply (Real.log_le_log (by positivity) H').trans
  rw [Real.log_pow]
  push_cast
  exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])

end Erdos749.Lagoon
