import Erdos749.FlagAbundant

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Flag

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {p q t L : ℕ} {V : Finset ℕ}

open Real

def rate (D B : Set ℕ) (C : ℕ) :=
  ∃ᶠ n : ℕ in atTop, log (n:ℝ) / log (log n) ≤ (C:ℝ) * mixed D B n

lemma convert {C : ℕ} (hc : 0 < C)
    (h : ∃ᶠ n in atTop, n < mixed D B n ^ (C * mixed D B n)) :
    rate D B C := by
  have ht := (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).eventually_ge_atTop 1
  refine (h.and_eventually (ht.and (eventually_gt_atTop 0))).mono ?_
  intro n hh
  obtain ⟨hn,ht,hu⟩ := hh
  let r := mixed D B n
  have ht' : 1 ≤ log (log n) := ht
  have hn' : 0 < (n:ℝ) := by positivity
  have hr : 0 < r := by
    by_contra! h
    change n < r ^ (C * r) at hn
    rw [show r = 0 by omega,mul_zero,pow_zero] at hn
    omega
  apply (div_le_iff₀ (by linarith : 0 < log (log n))).mpr
  change log n ≤ (C:ℝ)*r*log (log n)
  by_cases hb : (r:ℝ) ≤ log n
  · have hh : (n:ℝ) < (r:ℝ) ^ (C*r) := by exact_mod_cast hn
    have hh' := log_lt_log hn' hh
    rw [log_pow,Nat.cast_mul] at hh'
    exact hh'.le.trans (mul_le_mul_of_nonneg_left (log_le_log (by positivity) hb)
      (by positivity))
  · have hC : (1:ℝ) ≤ C := by exact_mod_cast hc
    exact (le_of_not_ge hb).trans ((le_mul_of_one_le_left (by positivity) hC).trans
      (le_mul_of_one_le_right (by positivity) ht'))

theorem dense_rate (h : tests D) (hc : ∀ n, sumRep B n < 2^(k+1))
    (hb : 0 < (B+B).lowerDensity) : rate D B (costFactor k k) :=
  convert (by unfold costFactor span extent alphabetExp radixExp; positivity)
    (test.alarm_of_many (h k k) hc (critical k hb))

theorem above_threshold (h : tests D) (hg : q*(3^k-1) < p*(2*3^k)) :
    ∃ C : ℕ, 0 < C ∧ ∀ B : Set ℕ, (∀ n, sumRep B n < 2^(k+1)) → abundant B p q →
      rate D B C := by
  obtain ⟨C,hC,hh⟩ := tests_rate h hg
  exact ⟨C,hC,fun B hb ht => convert hC (hh B hb ht)⟩

end Erdos749.Trap.Flag
