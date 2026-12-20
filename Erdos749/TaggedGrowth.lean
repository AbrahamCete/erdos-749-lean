import Erdos749.TaggedCompact

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Tagged.Scheme

open Filter AdditiveCombinatorics

variable (s : Scheme)

def Rate (α : ℝ) := α*((s.h:ℝ)+s.t+5) < s.e-2

lemma eventual_rate {α : ℝ} (h : s.Rate α) :
    ∃ j ≥ s.cutoff, ∀ k ≥ j, ∀ N ≥ s.B^k, N < s.B^(k+1) →
      (N:ℝ)^α ≤ (s.keep k:ℝ) := by
  let c := α*((s.h:ℝ)+s.t+5)
  have hc : 0 < (s.e:ℝ)-2-c := sub_pos.mpr h
  obtain ⟨j,hj⟩ := exists_nat_gt (c/((s.e:ℝ)-2-c))
  refine ⟨j+s.cutoff,by omega,?_⟩
  intro k hk N hN hN'
  have hn : (0:ℝ) < N := by exact_mod_cast (pow_pos s.B_pos k).trans_le hN
  have hb : (0:ℝ) < s.keep k := by exact_mod_cast s.keep_pos k
  rcases le_total α 0 with ha|ha
  · have hh : (1:ℝ) ≤ N := by exact_mod_cast (pow_pos s.B_pos k).trans_le hN
    exact (Real.rpow_le_one_of_one_le_of_nonpos hh ha).trans
      (by exact_mod_cast s.keep_pos k)
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hn α) hb).mp
  rw [Real.log_rpow hn]
  have hu := Real.log_le_log hn (by exact_mod_cast hN'.le : (N:ℝ) ≤ ↑(s.B^(k+1)))
  rw [s.B_power,Nat.cast_pow,Real.log_pow] at hu
  rw [keep,Nat.cast_pow,Real.log_pow,Nat.cast_mul,Nat.cast_sub (by have := s.rate_pos; omega)]
  push_cast at hu ⊢
  have he : c / ((s.e:ℝ)-2-c) < k := hj.trans_le (by exact_mod_cast (show j ≤ k by omega))
  rw [div_lt_iff₀ hc] at he
  unfold c at he
  linarith only [mul_le_mul_of_nonneg_left hu ha,
    mul_lt_mul_of_pos_right he (Real.log_pos (by norm_num : (1:ℝ) < 2))]

theorem growth {α : ℝ} (h : s.Rate α) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ n, sumRep A n ≤ 2*s.g) ∧
      ∀ᶠ N : ℕ in atTop, (N:ℝ)^α ≤ ((box A N).card : ℝ) := by
  obtain ⟨A,hc,hA⟩ := s.shell_theorem
  obtain ⟨j,hj,he⟩ := s.eventual_rate h
  refine ⟨A,s.shell_infinite hA,hc,?_⟩
  filter_upwards [eventually_ge_atTop (s.B^j)] with N hN
  obtain ⟨k,hk,hl,hu⟩ := s.bracket hN
  exact (he _ hk _ hl hu).trans (by exact_mod_cast hA _ (hj.trans hk) _ hl)

end Erdos749.Tagged.Scheme
