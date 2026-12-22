import Erdos749.InletRegister

/-! A genuinely exponential discount for the old history. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}

variable [Fact P.Prime] [NeZero K] {a : ZMod P × ZMod P}

variable {r s : ZMod P}

variable {F : ℕ → Finset (ZMod P)}
open Erdos749.Trellis
open Erdos749.Beacon Real
variable {b B : ℝ} {M : Finset (Finset (ZMod P))}

def quote (j : ℕ) := (j:ℝ) * log 2

lemma quote_ge (j : ℕ) : (j:ℝ)/2 ≤ quote j := by
  unfold quote
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9]) (by positivity)

lemma quote_pos (j : ℕ) : 0 ≤ quote j := le_trans (by positivity) (quote_ge _)

lemma quote_exp (j : ℕ) : exp (quote j) = 2^j := by
  rw [quote,exp_nat_mul,exp_log (by norm_num)]

omit [NeZero K] in
lemma total (hB : 0 < B) (hvol : #(board X P K t) ≤ 2^(k+j))
    (hD : ∀ x, demand m (gathered Y K a t i x) ≤ 1/(2:ℝ)^(k+2*j)) :
    ∑ x ∈ board X P K t,
      (exp (quote j)-1)*(B*demand m (gathered Y K a t i x)) ≤ B := by
  calc
    _ ≤ ∑ _ ∈ board X P K t, (2:ℝ)^j*(B*(1/(2:ℝ)^(k+2*j))) := by
      rw [quote_exp]
      apply sum_le_sum
      intro x _
      exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (hD x) hB.le)
        (mul_nonneg hB.le (demand_pos ..).le) (by positivity)
    _ ≤ (2:ℝ)^(k+j)*(2^j*(B*(1/(2:ℝ)^(k+2*j)))) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hvol) (by positivity)
    _ = _ := by
      rw [← mul_assoc,← pow_add,show k+j+j=k+2*j by omega]
      field_simp

omit [NeZero K] in
lemma rate_limit (hb : 0 < b) (hB : 0 < B) (hc : 10*(b+B) ≤ c)
    (hw : 0 < w) (hl : w ≤ 2^(3*m)) (hm : 2 ≤ m)
    (hvol : #(board X P K t) ≤ 2^(k+j))
    (hD : ∀ x, demand m (gathered Y K a t i x) ≤ 1/(2:ℝ)^(k+2*j))
    (hh : ∑ x ∈ board X P K t, debit m B (gathered Y K a t i x) (F x) t (quote j)
      ≤ b*log (↑(w*3 : ℕ))) :
    j * rate X Y K a F t i ≤ c*m := by
  have ht := total hB hvol hD
  have he := hh.trans (mul_le_mul_of_nonneg_left (meter_log hw hl hm) hb.le)
  unfold Beacon.debit at he
  rw [sum_sub_distrib,← mul_sum,← Nat.cast_sum] at he
  let r := rate X Y K a F t i
  have hr : quote j * r ≤ b*(4*m)+B := by unfold r rate; linarith
  have hq := mul_le_mul_of_nonneg_right (quote_ge j) (Nat.cast_nonneg (α:=ℝ) r)
  have hc' := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) m)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hy : (j:ℝ)*r ≤ (c:ℝ)*m := by
    nlinarith [mul_le_mul_of_nonneg_left hm' hB.le,mul_nonneg hb.le (Nat.cast_nonneg (α:=ℝ) m)]
  exact_mod_cast hy

end Erdos749.Inlet
