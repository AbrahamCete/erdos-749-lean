import Erdos749.HarborQuotaDraw
import Erdos749.HarborRecursion
import Erdos749.HarborDensity

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Harbor
open Trellis

open scoped BigOperators Pointwise
variable {n l x Q C : ℕ} {b B η : ℝ} {k : ℕ → ℕ}

theorem stages (stock : Stock Q C b B) (hk : Monotone k)
    (ht : ∀ᶠ n in atTop, Cheap B C (k n) n) :
    ∃ F : State, (∀ n, (F n).card ≤ 2*k n*2^n) ∧
      (∀ᶠ n in atTop, (lost (F n) : ℝ) ≤ localMiss Q C (k n)*4^n) ∧
      Pace (pile F) tempo := by
  let R (n : ℕ) (F : State) (S : Finset (Word n)) : Prop :=
    S.card ≤ 2*k n*2^n ∧ (Cheap B C (k n) n → Purchase (history F n) Q C (k n) b S)
  have he : ∃ F : State, ∀ n, R n F (F n) := by
    refine serial (α := fun i => Finset (Word i)) R ?_ ?_
    · intro n F G h S hs
      unfold R at hs ⊢
      rwa [← history_congr F G h]
    intro n F hF
    by_cases h : Cheap B C (k n) n
    · have ha : ((history F n).card : ℝ) ≤ 34*(k n:ℝ)*2^n := by
        rw [show 34*(k n:ℝ) = 17*(2*(k n:ℝ)) by ring]
        apply history_size (by positivity)
        intro i hi
        have hb := (hF i hi).1.trans
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hk hi.le)))
        exact_mod_cast hb
      obtain ⟨S,hS⟩ := buy stock h ha
      exact ⟨S,hS.size,fun _ => hS⟩
    exact ⟨∅,by simp,fun hn => (h hn).elim⟩
  obtain ⟨F,hF⟩ := he
  refine ⟨F,fun n => (hF n).1, ht.mono (fun n hn => ((hF n).2 hn).lost), ?_⟩
  have hb := stock.bpos
  apply charge_log (by positivity : 0 < 4+40*b)
  exact ht.mono (fun n hn => ((hF n).2 hn).charge)

def allot (M n : ℕ) := (n / M).sqrt.sqrt

lemma allot_mono (M : ℕ) : Monotone (allot M) :=
  fun _ _ h => Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt (Nat.div_le_div_right h))

lemma allot_high {M : ℕ} (hm : 0 < M) : Tendsto (allot M) atTop atTop := by
  apply tendsto_atTop.2
  intro t
  filter_upwards [eventually_ge_atTop (t*t*(t*t)*M)] with n hn
  exact Nat.le_sqrt.mpr (Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le hm).mpr hn))

lemma allot_limit {M k : ℕ} (hm : 0 < M) (hk : k ≤ allot M n) :
    (k:ℝ)^4*M ≤ (n:ℝ) := by
  have h := (Nat.le_div_iff_mul_le hm).mp (Nat.le_sqrt.mp (Nat.le_sqrt.mp hk))
  rw [show (k:ℝ)^4 = k*k*(k*k) by ring]
  exact_mod_cast h


lemma allot_price {M j : ℕ} (hm : 0 < M) (hj : j ≤ allot M n)
    {r : ℝ} (hr : r^2 ≤ M) : r * j^2 ≤ √(n:ℝ) := by
  by_cases hh : 0 ≤ r * j^2
  · rw [Real.le_sqrt hh (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (j:ℝ)^4),
      allot_limit hm hj]
  · exact (not_le.mp hh).le.trans (sqrt_nonneg _)

lemma allot_cheap (C : ℕ) (B : ℝ) :
    ∃ M : ℕ, 0 < M ∧ ∀ n ≥ 100000000, ∀ j > 0, j ≤ allot M n → Cheap B C j n := by
  obtain ⟨M,hM⟩ := exists_nat_gt (170000 + (68*B)^2 + (4*(C:ℝ))^2)
  have he : 170000 ≤ (M:ℝ) := by nlinarith [sq_nonneg (68*B),sq_nonneg (4*(C:ℝ))]
  have hm : 0 < M := by exact_mod_cast (show 0 < (M:ℝ) by linarith)
  refine ⟨M,hm,?_⟩
  intro n hn j hj hu
  refine ⟨hn,hj,?_,allot_price hm hu (by nlinarith [sq_nonneg (4*(C:ℝ))]),
    allot_price hm hu (by nlinarith [sq_nonneg (68*B)])⟩
  have hw : 170000 ≤ M := by exact_mod_cast he
  have hl := (Nat.le_div_iff_mul_le hm).mp (Nat.le_sqrt.mp (Nat.le_sqrt.mp hu))
  have hs : j*170000 ≤ n :=
    (Nat.mul_le_mul (show j ≤ j*j*(j*j) by
      rw [show j*j*(j*j) = j^4 by ring]; exact Nat.le_self_pow (by decide) j) hw).trans hl
  have ht := Nat.lt_two_pow_self (n := n/5000)
  omega

lemma quota (C : ℕ) (B : ℝ) {k : ℕ → ℕ} (hk : Monotone k)
    (ht : ∀ᶠ n in atTop, 0 < k n) :
    ∃ M : ℕ, 0 < M ∧ Monotone (fun n => min (k n) (allot M n)) ∧
      ∀ᶠ n in atTop, Cheap B C (min (k n) (allot M n)) n := by
  obtain ⟨M,hM,h⟩ := allot_cheap C B
  refine ⟨M,hM,hk.min (allot_mono M), ?_⟩
  filter_upwards [eventually_ge_atTop 100000000, ht,
    (allot_high hM).eventually (eventually_gt_atTop 0)] with n hn he hs
  exact h n hn _ (lt_min he hs) (min_le_right ..)

end Erdos749.Harbor
