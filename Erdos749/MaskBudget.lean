import Erdos749.MaskCollision

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Janson

/-!
Keep the linear term in the overlap expansion separate. All higher
overlaps can be estimated together by the ordinary difference energy.
-/

variable {X : Type} {q M k s : ℕ}

lemma binomial_charge {x c : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (hc : 0 ≤ c) (k : ℕ) :
    (1+c*x)^k - 1 ≤ k*c*x + (1+c)^k*x^2 := by
  suffices hh : (1+c*x)^k - 1 - k*c*x ≤ ((1+c)^k-1-k*c)*x^2 by
    linarith only [hh,mul_nonneg (by positivity : 0 ≤ 1+k*c) (sq_nonneg x)]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ]
    have hn : 0 ≤ (1+c)^k-1-k*c := by
      linarith only [one_add_mul_le_pow (by linarith : -2 ≤ c) k]
    linarith only [mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1+c*x),
      mul_nonneg (mul_nonneg hn (sq_nonneg x))
        (mul_nonneg hc (sub_nonneg.mpr hu))]

lemma scaled_charge {U : ℝ} (hk : 0 < k) (hs : 0 < s) (hu : 0 ≤ U) (hh : U ≤ k*(s:ℝ))
    (q : ℕ) :
    ((s:ℝ)^2 + q*U)^k - ((s:ℝ)^2)^k ≤
      ((s:ℝ)^2)^k * ((k*q/s^2)*U + ((1+k*q/(s:ℝ))^k / (k*s)^2)*U^2) := by
  have he : 0 < (s:ℝ) := by exact_mod_cast hs
  have ht : 0 < (k:ℝ) := by exact_mod_cast hk
  let c := (k:ℝ)*q/s
  let x := U/((k:ℝ)*s)
  have hc : 0 ≤ c := by unfold c; positivity
  have hx : 0 ≤ x := by unfold x; positivity
  have h1 : x ≤ 1 := (div_le_one (by positivity)).mpr hh
  have hm := mul_le_mul_of_nonneg_left (binomial_charge hx h1 hc k)
    (by positivity : 0 ≤ ((s:ℝ)^2)^k)
  rw [mul_sub,mul_one,← mul_pow] at hm
  have h0 : (s:ℝ)^2*(1+c*x) = s^2 + q*U := by dsimp [c,x]; field_simp
  rw [h0] at hm
  refine hm.trans_eq ?_
  dsimp [c,x]
  field_simp

def budget (k s q : ℕ) (B : ℝ) : ℝ :=
  (k:ℝ)^3*q + B*(1+k*q/(s:ℝ))^k

structure EnergyTest (k s : ℕ) (U : Fin M → Fin M → ℝ) (B : ℝ) : Prop where
  nn : ∀ i j, 0 ≤ U i j
  le : ∀ i j, U i j ≤ k*(s:ℝ)
  one : ∑ i, ∑ j, U i j ≤ M * (k*(s:ℝ))^2
  two : ∑ i, ∑ j, U i j^2 ≤ M * B * (k*(s:ℝ))^2

lemma sum_charge {U : Fin M → Fin M → ℝ} {B : ℝ}
    (hk : 0 < k) (hs : 0 < s) (h : EnergyTest k s U B) (q : ℕ) :
    (∑ n, ∑ m, (((s:ℝ)^2 + q*U n m)^k - ((s:ℝ)^2)^k)) ≤
      ((s:ℝ)^2)^k * (M * budget k s q B) := by
  refine le_trans (sum_le_sum (fun n _ => sum_le_sum (fun m _ =>
    scaled_charge hk hs (h.nn n m) (h.le n m) q))) ?_
  simp only [← Finset.mul_sum,sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (add_le_add (mul_le_mul_of_nonneg_left h.one (by positivity))
    (mul_le_mul_of_nonneg_left h.two (by positivity))).trans_eq ?_
  have he : 0 < (s:ℝ) := by exact_mod_cast hs
  have ht : 0 < (k:ℝ) := by exact_mod_cast hk
  unfold budget
  field_simp

lemma budgeted [NeZero q] {f : Chart X M k s} {U : Fin M → Fin M → ℝ} {B : ℝ}
    (hk : 0 < k) (hs : 0 < s) (hu : rowBound f U) (h : EnergyTest k s U B) :
    dependency (picks f) q * M ≤ budget k s q B * total (picks f) q ^ 2 := by
  refine (mul_le_mul_of_nonneg_right ((price_table (q := q) hu).trans
    (mul_le_mul_of_nonneg_left (sum_charge hk hs h q) (sq_nonneg _))) (Nat.cast_nonneg _)).trans_eq ?_
  rw [total_picks, ← pow_mul (s:ℝ), mul_comm 2 k, pow_mul]
  ring

end Erdos749.Janson
