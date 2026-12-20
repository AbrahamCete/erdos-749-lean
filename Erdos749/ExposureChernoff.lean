import Erdos749.ExposureTilt

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Exposure

/-! The tilted measure bound is uniform in the observable, including
signed observables with arbitrary vertex-dependent coefficients. -/

variable {t e : ℝ} (hi : Bool)

def level (hi : Bool) (e : ℝ) := if hi then 1+e else 1-e
def gain (hi : Bool) (t e : ℝ) := level hi e * log (factor hi t) - (factor hi t - 1)
def far (hi : Bool) (e u : ℝ) (F : Bits) : Prop :=
  if hi then level hi e * u < (F.card:ℝ) else (F.card:ℝ) < level hi e * u
def tail (hi : Bool) (e u : ℝ) (f : Bits → ℝ) (F : Bits) :=
  if far hi e u F then |f F| else 0

lemma factor_pos (ht : t < 1) : 0 < factor hi t := by
  have hh := sub_pos.mpr ht
  unfold factor
  split <;> positivity

lemma gain_pos (he : e ≤ 1) (ht : 0 < t) (hs : 4*t < e) : 0 < gain hi t e := by
  have hu : 0 < 1-t := by linarith
  have hx := one_sub_inv_le_log_of_pos (factor_pos hi (by linarith : t < 1))
  cases hi
  · simp only [gain,level,factor,Bool.false_eq_true,ite_false] at *
    have hh : 0 < (1-e)*(1-(1-t)⁻¹) - ((1-t)-1) := by
      field_simp
      nlinarith
    linarith only [hh,mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr he)]
  · simp only [gain,level,factor,ite_true,inv_inv] at *
    have hh : 0 < (1+e)*(1-(1-t)) - ((1-t)⁻¹-1) := by
      have hq : 0 < (1+e)*(1-t)-1 := by nlinarith
      field_simp
      rw [zero_mul]
      exact mul_pos (by linarith) hq
    linarith only [hh,mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ 1+e)]

lemma exp_weight {u : ℝ} {F : Bits} (ht : 0 ≤ t) (ht' : t < 1)
    (hf : far hi e u F) :
    exp (level hi e * u * log (factor hi t)) ≤ (factor hi t)^F.card := by
  have hr := factor_pos hi ht'
  conv_rhs => rw [← exp_log hr,← exp_nat_mul]
  rw [exp_le_exp]
  cases hi
  · apply mul_le_mul_of_nonpos_right
    · exact le_of_lt (by simpa [far] using hf)
    · apply log_nonpos hr.le
      simp [factor,ht]
  · apply mul_le_mul_of_nonneg_right
    · exact le_of_lt (by simpa [far] using hf)
    · apply log_nonneg
      simpa [factor] using (one_le_inv₀ (sub_pos.mpr ht')).mpr (sub_le_self 1 ht)

lemma normal_bound (b : Coin) (S : Bits) (ht : t < 1) :
    normal hi b S t ≤ exp (mass b S * (factor hi t-1)) := by
  have hp := factor_pos hi ht
  induction S using Finset.induction_on with
  | empty => simp [normal,mass]
  | @insert i S hn ih =>
    rw [normal,prod_insert hn,mass,sum_insert hn,add_mul (b.p i),exp_add]
    apply mul_le_mul ((add_comm _ _).le.trans (add_one_le_exp _)) ih _ (exp_pos _).le
    exact prod_nonneg fun j _ => by nlinarith only [b.pos j,b.bound j,mul_nonneg (b.pos j) hp.le]

lemma charged (b : Coin) (S : Bits) (e : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (ht' : t < 1)
    (f : Bits → ℝ) :
    b.E S (fun F => if far hi e (mass b S) F then
      |(channel hi b t ht F).E S f| else 0) ≤
        exp (-(gain hi t e * mass b S)) * b.E S (fun F => |f F|) := by
  let c := level hi e * mass b S * log (factor hi t)
  apply le_of_mul_le_mul_left _ (exp_pos c)
  rw [← Coin.scale,← mul_assoc,← exp_add]
  have he : c + -(gain hi t e * mass b S) = mass b S * (factor hi t-1) := by
    unfold c gain
    ring
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (normal_bound hi b S ht')
    (b.nonneg fun _ => abs_nonneg _))
  rw [← transport hi b S ht ht']
  apply Coin.mono
  intro F
  have hp := (channel hi b t ht F).nonneg (S := S) (fun F => abs_nonneg (f F))
  split_ifs with h
  · refine mul_le_mul (exp_weight hi ht.1 ht' h) ?_ (abs_nonneg _)
      (pow_nonneg (factor_pos hi ht').le _)
    unfold Coin.E
    refine (abs_sum_le_sum_abs _ _).trans ?_
    exact sum_le_sum fun _ _ => by rw [abs_mul,abs_of_nonneg (Coin.wt_pos _ _ _)]
  · rw [mul_zero]
    exact mul_nonneg (pow_nonneg (factor_pos hi ht').le _) hp

end Erdos749.Moment.Exposure
