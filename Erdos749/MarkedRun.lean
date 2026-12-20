import Erdos749.MarkedScale

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Cubic
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Marked

/-! First interval: every block gains at least a constant amount of
energy. Second interval: charge this accumulated cost either to the
hole budget or to an expensive block. The latter cannot pay most of
the bill, by the logarithmic Parseval estimate. -/

variable {a : Coin} {H : Seq} {K P : ℝ} {d m i : ℕ}

def fixed (P : ℝ) := (64*P^2)^2*(160*P^18)
def price (P : ℝ) := (64*P^2)^2*24

structure Run (a : Coin) (H : Seq) (K P : ℝ) (d m : ℕ) : Prop extends Spec a H K where
  steps : Spaced K P d
  start : 0 < m
  long : P^8*(m:ℝ)^2 ≤ (2:ℝ)^m
  sparseH : budget H (horizon d m) ≤ (m:ℝ)^2

namespace Run

variable (u : Run a H K P d m)
include u

lemma strong : 0 < P := by linarith only [u.steps.large]

lemma block (hi : m ≤ i) (hi' : i < 3*m)
    (hc : en (level d (i+1)) a.p - en (level d i) a.p ≤ P) :
    Block a H K P (level d i) (root d (i+1)) := by
  refine ⟨u.toSpec,by unfold root; positivity,u.steps.large,u.steps.dom,
    u.steps.gap i,u.toSpec.initial u.steps i,?_,hc⟩
  have hh := level_le u.steps.pos u.start
  have he := ((budget_mono u.toSpec.pos ((level_mono d hi').trans (hh.1.trans hh.2))).trans
    u.sparseH)
  have hp := u.strong
  refine (mul_le_mul_of_nonneg_right he (pow_nonneg hp.le 8)).trans ?_
  rw [mul_comm]
  refine u.long.trans ?_
  rw [root,Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num)
    ((hi.trans (Nat.le_succ _)).trans ((Nat.le_mul_of_pos_left _ u.steps.pos).trans
      (Nat.le_mul_of_pos_right _ (by decide))))

lemma step (hi : m ≤ i) (hi' : i < 3*m) :
    1 ≤ 64*P^2*(en (level d (i+1)) a.p - en (level d i) a.p) := by
  by_cases hc : en (level d (i+1)) a.p - en (level d i) a.p ≤ P
  · exact (u.block hi hi' hc).gain
  exact one_le_mul_of_one_le_of_one_le
    (by nlinarith only [u.steps.large]) (by linarith only [hc,u.steps.large])

lemma built : (m:ℝ) ≤ 64*P^2 * en (level d (2*m)) a.p := by
  have hh := sum_le_sum (s := Ico m (2*m)) fun i hi =>
    u.step (mem_Ico.mp hi).1 (by have := (mem_Ico.mp hi).2; omega)
  rw [sum_const,Nat.card_Ico,show 2*m-m=m by omega,nsmul_eq_mul,mul_one,
    ← Finset.mul_sum,sum_Ico_sub (f := fun i => en (level d i) a.p) (by omega)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (en_nonneg _ _)) (by positivity))

lemma toll (hi : 2*m ≤ i) (hi' : i < 3*m) :
    (m:ℝ) ≤ fixed P + price P * (budget H (level d (i+1)) - budget H (level d i)) +
      ((m:ℝ)/P)*(en (level d (i+1)) a.p - en (level d i) a.p) := by
  have hp := u.strong
  have he := level_mono d (Nat.le_succ i)
  by_cases hc : en (level d (i+1)) a.p - en (level d i) a.p ≤ P
  · have hb := u.block (by omega) hi' hc
    have hh := u.built.trans (mul_le_mul_of_nonneg_left
      ((en_mono (level_mono d hi) _).trans hb.debt) (by positivity))
    refine le_add_of_le_of_nonneg (hh.trans_eq ?_) (mul_nonneg (by positivity)
      (sub_nonneg.mpr (en_mono he _)))
    rw [fixed,price]
    unfold level
    ring
  · have hh := mul_le_mul_of_nonneg_left (le_of_not_ge hc) (by positivity : 0 ≤ (m:ℝ)/P)
    rw [div_mul_cancel₀ _ hp.ne'] at hh
    exact le_add_of_nonneg_of_le (add_nonneg (by unfold fixed; positivity)
      (mul_nonneg (by unfold price; positivity) (sub_nonneg.mpr (budget_mono u.toSpec.pos he)))) hh

lemma charge : (m:ℝ)^2/2 ≤ m*fixed P + price P*budget H (horizon d m) := by
  have hp := u.strong
  have hh := sum_le_sum (s := Ico (2*m) (3*m)) fun i hi =>
    u.toll (mem_Ico.mp hi).1 (mem_Ico.mp hi).2
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,Nat.card_Ico,
    show 3*m-2*m=m by omega,nsmul_eq_mul,nsmul_eq_mul,← Finset.mul_sum,← Finset.mul_sum,
    sum_Ico_sub (f := fun i => budget H (level d i)) (by omega),
    sum_Ico_sub (f := fun i => en (level d i) a.p) (by omega)] at hh
  have hl := level_le u.steps.pos u.start
  have hx : budget H (level d (3*m)) - budget H (level d (2*m)) ≤ budget H (horizon d m) :=
    (sub_le_self _ (sum_nonneg fun _ _ => u.toSpec.pos _)).trans (budget_mono u.toSpec.pos
      (hl.1.trans hl.2))
  have hg := (sub_le_self _ (en_nonneg (level d (2*m)) a.p)).trans
    (u.toSpec.final u.steps u.start u.sparseH)
  have hu : (m:ℝ)/P*(P*m/2) = (m:ℝ)^2/2 := by field_simp
  linarith only [hh,mul_le_mul_of_nonneg_left hx (by unfold price; positivity : 0 ≤ price P),
    mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (m:ℝ)/P),hu]

end Run

end Erdos749.Moment.Marked
