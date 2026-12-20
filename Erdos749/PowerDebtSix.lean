import Erdos749.PowerDebtNoise

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Cubic Erdos749.Moment.Marked
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.PowerDebt

/-! A sixth-moment bound with no equal-probability assumption. -/

variable {a : Coin} {n N i k : ℕ} {v : Weights} {S : Finset ℕ}

def evenTest (k : ℕ) :=
  ∀ x t : ℝ, |x| ≤ 1 →
    x * (x+t)^(k+1) ≤ x * t^(k+1) + 32*(x^2 + x^2*t^k)

lemma test_two : evenTest 2 := by
  intro x t hx
  have hx2 : x^2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have h : 3*t^2 + 3*t*x + x^2 ≤ 32*(1+t^2) := by
    nlinarith only [hx2,sq_nonneg (t-x),sq_nonneg t]
  norm_num
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg x)]

lemma test_four : evenTest 4 := by
  intro x t hx
  have hx4 : x^4 ≤ 1 := by
    have := pow_le_pow_left₀ (abs_nonneg x) hx 4
    rwa [Even.pow_abs (by decide : Even 4),one_pow] at this
  have h : 5*t^4 + 10*t^3*x + 10*t^2*x^2 + 5*t*x^3 + x^4 ≤ 32*(1+t^4) := by
    linarith only [hx4,sq_nonneg (t^2-t*x),sq_nonneg (t*x-x^2),sq_nonneg (t^2-x^2),
      sq_nonneg (t^2)]
  norm_num
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg x)]

lemma lift_even (h : Vertices a n N v) (hs : S ⊆ range N)
    (hk : k ≤ 4) (ht : evenTest k) {B : ℝ} (hb : 0 ≤ B)
    (hprev : ∀ i ∈ S, avg N v (fun F => drift a (S.erase i) F ^ k) ≤ B) :
    avg N v (fun F => drift a S F ^ (k+2)) ≤ 32 * mass a S * (1+B) := by
  have he (F) : drift a S F ^ (k+2) =
      ∑ i ∈ S, noise a i F * drift a S F ^ (k+1) := by
    rw [← sum_mul, pow_succ _ (k+1), mul_comm]
    rfl
  simp only [he]
  rw [avg_sum,mass,Finset.mul_sum,Finset.sum_mul]
  refine sum_le_sum fun i hi => ?_
  have hi' := hs hi
  have hs' := (erase_subset i S).trans hs
  have hz := cancel_one (k := k+1) h hi' hs' (empty_subset _) (notMem_erase i S)
    (notMem_empty i) (by simp; omega)
  have hc := cancel_sq (k := 0) h hi' hs' (empty_subset _) (notMem_erase i S)
    (notMem_empty i) (by simp)
  have hp := cancel_sq (k := k) h hi' hs' (empty_subset _) (notMem_erase i S)
    (notMem_empty i) (by simp; omega)
  simp only [avg,test,empty_subset,ite_true,mul_one,one_mul,pow_zero,norm h] at hz hc hp
  calc
    _ ≤ avg N v (fun F => noise a i F * drift a (S.erase i) F ^ (k+1) +
        32*((noise a i F)^2 + (noise a i F)^2*drift a (S.erase i) F ^ k)) := by
      exact sum_le_sum fun F hF => mul_le_mul_of_nonneg_left
        (by simp only [remove a hi F]; exact ht _ _ (noise_le _ _ _)) (h.pos _ (mem_powerset.mp hF))
    _ = 32 * var a i * (1+avg N v (fun F => drift a (S.erase i) F^k)) := by
      simp only [avg,mul_add,mul_left_comm (v _) 32,sum_add_distrib,← Finset.mul_sum,hz,hc,hp]
      ring
    _ ≤ 32 * var a i * (1+B) := by
      exact mul_le_mul_of_nonneg_left (add_le_add_right (hprev i hi) _)
        (mul_nonneg (by norm_num) (var_range a i).1)
    _ ≤ _ := by gcongr; exact (var_range a i).2

lemma variance (h : Vertices a n N v) (hs : S ⊆ range N) :
    avg N v (fun F => drift a S F ^ 2) = energy a S := by
  simpa [test] using second h hs (empty_subset _) (by simp) (by simp)

lemma fourth (h : Vertices a n N v) (hs : S ⊆ range N) :
    avg N v (fun F => drift a S F ^ 4) ≤ 32 * mass a S * (1+mass a S) := by
  apply lift_even h hs (by decide : 2 ≤ 4) test_two (mass_pos a _)
  intro i _
  rw [variance h ((erase_subset i S).trans hs)]
  exact (energy_le _ _).2.trans
    (sum_le_sum_of_subset_of_nonneg (erase_subset i S) fun j _ _ => a.pos j)

theorem sixth (h : Vertices a n N v) (hs : S ⊆ range N) :
    avg N v (fun F => drift a S F ^ 6) ≤ 2048 * (1+mass a S)^3 := by
  have hm := mass_pos a S
  refine (lift_even h hs (by decide : 4 ≤ 4) test_four
    (show 0 ≤ 32 * mass a S * (1+mass a S) by positivity) ?_).trans ?_
  · intro i _
    have hx : mass a (S.erase i) ≤ mass a S :=
      sum_le_sum_of_subset_of_nonneg (erase_subset i S) fun j _ _ => a.pos j
    apply (fourth h ((erase_subset i S).trans hs)).trans
    have := mass_pos a (S.erase i)
    gcongr
  · linarith only [hm,sq_nonneg (mass a S),pow_nonneg hm 3]

end Erdos749.Moment.PowerDebt
