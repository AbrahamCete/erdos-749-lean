import Erdos749.AshBalance

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Ash
open Cedar Juniper

variable {a b c d e f g h i j k l m n p q r s t u v w x y z R H L N M : ℕ}

/-!
Choose the last feasible bit parameter. Its successor costs at most
four times as much on the logarithmic scale. The quadratic deficit
therefore loses just a square of the iterated logarithm.
-/

open Real
open Fir (height)

lemma outside (ht : 64 ≤ t) : t < threshold t := by
  have hh : t ≤ height t := Nat.lt_two_pow_self.le.trans (Fir.lower (by omega))
  exact lt_of_le_of_lt (by omega : t ≤ 128*height t) Nat.lt_two_pow_self

lemma bracket (hg : threshold 64 ≤ g) :
    ∃ t ≥ 64, threshold t ≤ g ∧ g < threshold (t+1) := by
  let P (t : ℕ) := threshold t ≤ g
  let t := Nat.findGreatest P g
  have h : 64 ≤ g := (outside le_rfl).le.trans hg
  have ht : 64 ≤ t := Nat.le_findGreatest (P:=P) h hg
  refine ⟨t,ht,Nat.findGreatest_spec (P:=P) h hg,?_⟩
  by_contra! hh
  exact Nat.findGreatest_is_greatest (P:=P) (show t < t+1 by omega)
    ((outside (by omega)).le.trans hh) hh

lemma ratio (ht : 64 ≤ t) : height (t+1) ≤ 4*height t := by
  simp only [Fir.height,Fir.stage,pow_succ]
  linarith only [Nat.mul_le_mul_right (2^t) (show 1 ≤ t by omega)]

lemma log_threshold (t : ℕ) : log (threshold t) = 128*height t*log 2 := by
  unfold threshold
  rw [Nat.cast_pow,log_pow]
  push_cast
  rfl

lemma bounds (ht : 64 ≤ t) (h1 : threshold t ≤ g) (h2 : g < threshold (t+1)) :
    0 < log g ∧ log g ≤ 512*height t ∧ (t:ℝ) ≤ 2*log (log g) := by
  have hp := (outside ht).trans_le h1
  have hl := log_le_log (by exact_mod_cast (show 0 < threshold t by unfold threshold;positivity))
    (Nat.cast_le.mpr h1)
  have hu := log_le_log (by exact_mod_cast (show 0 < g by omega))
    (Nat.cast_le.mpr h2.le)
  rw [log_threshold] at hl hu
  have hc : (2:ℝ)^t ≤ log g := by
    have hh : (2:ℝ)^t ≤ height t := by exact_mod_cast Fir.lower (by omega : 1 ≤ t)
    linarith only [hl,hh,mul_le_mul_of_nonneg_left
      log_two_gt_d9.le (Nat.cast_nonneg (height t) : (0:ℝ) ≤ _),Nat.cast_nonneg (α:=ℝ) (height t)]
  refine ⟨(by positivity : 0 < (2:ℝ)^t).trans_le hc,?_,?_⟩
  · have hh : (height (t+1):ℝ) ≤ 4*height t := by exact_mod_cast ratio ht
    linarith only [hu,hh,mul_le_mul_of_nonneg_left log_two_lt_d9.le
      (Nat.cast_nonneg (height (t+1)) : (0:ℝ) ≤ _),Nat.cast_nonneg (α:=ℝ) (height t)]
  · have hh := log_le_log (by positivity) hc
    rw [log_pow] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left log_two_gt_d9.le
      (Nat.cast_nonneg t : (0:ℝ) ≤ _),Nat.cast_nonneg (α:=ℝ) t]

def scaleRate (g : ℕ) := (log g / (2^30 * log (log g)))^2

lemma discount (ht : 64 ≤ t) (h1 : threshold t ≤ g) (h2 : g < threshold (t+1)) :
    scaleRate g ≤ (height t:ℝ)*tiers t*log 2 := by
  obtain ⟨hl,hu,he⟩ := bounds ht h1 h2
  have hp : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hh : 0 < log (log g) := by linarith only [he,hp]
  have hw : log g / (2^30 * log (log g)) ≤ (height t:ℝ) / (2^20*t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hu hp.le,
      mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (height t) : (0:ℝ) ≤ _)]
  have hw' : (height t:ℝ) ≤ 2*tiers t*(2^36*t^2) := by
    exact_mod_cast (show height t ≤ 2*tiers t*(2^36*t^2) from no_waste ht)
  apply (pow_le_pow_left₀ (by positivity) hw 2).trans
  have hl' : 1/2 ≤ log 2 := by linarith only [log_two_gt_d9]
  apply le_trans _ (mul_le_mul_of_nonneg_left hl' (by positivity :
    (0:ℝ) ≤ (height t:ℝ)*tiers t))
  rw [div_pow,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg (height t) : (0:ℝ) ≤ _),
    sq_nonneg (height t : ℝ)]

/-- One infinite set for each fixed half-cap. The loss is at most
exp(-c(log g/log log g)²) in the exponent, not a subpower in N. -/
theorem improved (hg : threshold 64 ≤ g) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ n, sumRep A n ≤ 2*g) ∧
      ∀ᶠ N : ℕ in atTop, (N:ℝ)^(1/2-exp (-((log g/(2^30*log (log g)))^2))) ≤
        ((Erdos749.box A N).card : ℝ) := by
  obtain ⟨t,ht,h1,h2⟩ := bracket hg
  exact grid ht h1 (discount ht h1 h2)

end Erdos749.Ash
