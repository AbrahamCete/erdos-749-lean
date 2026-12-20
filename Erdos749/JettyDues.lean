import Erdos749.JettyWatch

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Jetty
open Trellis Harbor Splice Timber

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}
variable {L Q C : ℕ} {u v : Bool} {P : Shell n k} {R : Shell l j}
variable {U V : Word n} {Y : Finset ℕ}

variable {K : ℕ → ℕ}
variable {F : Fleet K} {z : Word n}

variable {b₀ B : ℝ}

namespace Ready
variable (h : Ready n L B)
include h

lemma log_cash : log (lane n).width ≤ (purse n:ℝ) :=
  h.logarithm.trans (by exact_mod_cast h.span_le)

lemma clock_pos : 0 < tempo (lane n).width :=
  div_pos (by linarith [h.width]) h.log_pos

lemma center_dues (j : ℕ) :
    log (lane n).width * (((epoch n+1)*(j+2):ℕ):ℝ) ≤
      laterTilt (rung n j) * (80000*(1/(((j:ℝ)+1)^2))) := by
  rw [laterTilt,rung,radius]
  push_cast
  let R := (epoch n:ℝ)+1
  let J := (j:ℝ)+1
  have hr : 1 ≤ R := by unfold R;linarith [(Nat.cast_nonneg (α:=ℝ) (epoch n))]
  have hj : 1 ≤ J := by unfold J;linarith [(Nat.cast_nonneg (α:=ℝ) j)]
  have he : log (lane n).width * (R*((j:ℝ)+2)) ≤ R*(R*(2*J)) :=
    mul_le_mul h.logarithm (mul_le_mul_of_nonneg_left (by unfold J;linarith) (by linarith))
      (by unfold R;positivity) (by linarith)
  refine he.trans ?_
  have hs : R^2*J^3 ≤ R^4*J^4 :=
    mul_le_mul (pow_le_pow_right₀ hr (by decide)) (pow_le_pow_right₀ hj (by decide))
      (by positivity) (by positivity)
  change R*(R*(2*J)) ≤ R^4*J^4/40000*(80000*(1/J^2))
  have hz : 0 < J := by linarith
  field_simp
  nlinarith

lemma outer_dues :
    log (lane n).width * (purse n:ℝ) ≤ laterTilt (gate n) * 40000 := by
  have hh : purse n ^ 2 ≤ gate n := by
    have hu := h.reserve (by decide : 3 ≤ 800)
    have hv := Nat.mul_le_mul_right (purse n ^ 2) (show 64 ≤ purse n by have := h.rich;omega)
    rw [pow_succ, mul_comm (purse n^2)] at hu
    unfold gate;omega
  have he := mul_le_mul_of_nonneg_right h.log_cash (Nat.cast_nonneg (α:=ℝ) (purse n))
  unfold laterTilt
  rw [div_mul_cancel₀ _ (by norm_num)]
  exact he.trans (by rw [← sq];exact_mod_cast hh)

lemma small :
    (purse n:ℝ)^7 ≤ tempo (lane n).width := by
  rw [tempo,le_div_iff₀ h.log_pos]
  exact (mul_le_mul_of_nonneg_left h.log_cash (by positivity)).trans (by
    rw [← pow_succ];exact_mod_cast h.reserve (by decide))

lemma unit : 1 ≤ tempo (lane n).width :=
  le_trans (one_le_pow₀ (by exact_mod_cast purse_one n)) h.small

lemma distant :
    √(n:ℝ) * purse n ≤ tempo (lane n).width := by
  rw [tempo,le_div_iff₀ h.log_pos]
  apply le_trans (mul_le_mul_of_nonneg_left h.log_cash (by positivity))
  have he : (n:ℝ) ≤ (lane n).width * (purse n:ℝ) := by exact_mod_cast h.close
  have hp : (purse n:ℝ)^5 ≤ (lane n).width := by exact_mod_cast h.reserve (by decide)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  calc
    _ = n*(purse n:ℝ)^4 := by ring
    _ ≤ ((lane n).width * (purse n:ℝ))*(purse n:ℝ)^4 :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ = (lane n).width * (purse n:ℝ)^5 := by ring
    _ ≤ _ := by rw [sq];exact mul_le_mul_of_nonneg_left hp (by positivity)

end Ready

end Erdos749.Jetty
