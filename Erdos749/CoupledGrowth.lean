import Erdos749.CoupledSequence

open Finset Real Erdos749.Tagged Erdos749.Tagged.Scheme
open scoped Classical
noncomputable section
namespace Erdos749.Coupled.Plan

open AdditiveCombinatorics Filter
variable (P : Plan)

theorem shell_theorem : ∃ A : Set ℕ, (∀ n, sumRep A n ≤ 2*P.s.g) ∧
    ∀ k ≥ P.start, ∀ N ≥ P.base k, P.keep k ≤ (box A N).card := by
  choose F hF using P.finite_set
  let bits (j i : ℕ) := decide (i ∈ F j)
  obtain ⟨x,_,φ,hφ,hx⟩ := isCompact_univ.tendsto_subseq
    (fun j => Set.mem_univ (bits j))
  let A := {i : ℕ | x i = true}
  have local_eq (m : ℕ) :
      ∃ j ≥ m, ∀ i < m, i ∈ F j ↔ i ∈ A := by
    have he : ∀ᶠ j in atTop, ∀ i ∈ range m, bits (φ j) i = x i := by
      apply (eventually_all_finset _).mpr
      intro i _
      have ht := tendsto_pi_nhds.mp hx i
      rw [nhds_discrete] at ht
      exact tendsto_pure.mp ht
    obtain ⟨j,hj,hj'⟩ := (he.and (eventually_ge_atTop m)).exists
    refine ⟨φ j,hj'.trans (hφ.id_le j),fun i hi => ?_⟩
    change i ∈ F (φ j) ↔ x i = true
    rw [← hj i (mem_range.mpr hi)]
    simp [bits]
  refine ⟨A,?_,?_⟩
  · intro n
    obtain ⟨j,_,hj⟩ := local_eq (n+1)
    have he : fibers A n = fibers (F j) n := by
      ext p
      rw [mem_fibers,mem_fibers]
      apply and_congr_right
      intro hh
      rw [hj _ (by omega : p.1 < n+1),hj _ (by omega : p.2 < n+1)]
    rw [sumRep_eq,he,← sumRep_eq]
    exact (hF j).1 n
  · intro k hk N hN
    obtain ⟨j,hj,hb⟩ := local_eq (N+k)
    apply le_trans ((hF j).2 k hk (by omega))
    apply card_le_card
    intro i hi
    obtain ⟨hi,h⟩ := mem_box.mp hi
    exact mem_box.mpr ⟨hi.trans_le hN,(hb i (by omega)).mp h⟩

lemma shell_infinite {A : Set ℕ}
    (h : ∀ k ≥ P.start, ∀ N ≥ P.base k, P.keep k ≤ (box A N).card) : A.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  let k := n+P.start
  have hk : P.start ≤ k := by unfold k; omega
  by_contra! hh
  have he : box A (P.base k) ⊆ range (n+1) := fun i hi =>
    mem_range.mpr (Nat.lt_succ_iff.mpr (hh i (mem_box.mp hi).2))
  have hb := card_le_card he
  rw [card_range] at hb
  have hl : k < P.keep k := by
    apply lt_of_le_of_lt _ (Nat.lt_two_pow_self (n := (P.E-7)*k))
    exact Nat.le_mul_of_pos_left _ (by unfold E; have := P.s.rate_pos; have := P.u.rate_pos; omega)
  have ht := h k hk (P.base k) le_rfl
  unfold k at *
  have := P.start_ge
  omega

def Rate (α : ℝ) := α*((P.s.h:ℝ)+P.s.t+5) < P.E-7

lemma eventual_rate {α : ℝ} (h : P.Rate α) :
    ∃ j ≥ P.start, ∀ k ≥ j, ∀ N ≥ P.s.B^k, N < P.s.B^(k+1) →
      (N:ℝ)^α ≤ (P.keep k:ℝ) := by
  let c := α*((P.s.h:ℝ)+P.s.t+5)
  have hc : 0 < (P.E:ℝ)-7-c := sub_pos.mpr h
  obtain ⟨j,hj⟩ := exists_nat_gt (c/((P.E:ℝ)-7-c))
  refine ⟨j+P.start,by omega,?_⟩
  intro k hk N hN hN'
  have hn : (0:ℝ) < N := by exact_mod_cast (pow_pos P.s.B_pos k).trans_le hN
  have hb : (0:ℝ) < P.keep k := by exact_mod_cast P.keep_pos k
  rcases le_total α 0 with ha|ha
  · have hh : (1:ℝ) ≤ N := by exact_mod_cast (pow_pos P.s.B_pos k).trans_le hN
    exact (Real.rpow_le_one_of_one_le_of_nonpos hh ha).trans
      (by exact_mod_cast P.keep_pos k)
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hn α) hb).mp
  rw [Real.log_rpow hn]
  have hu := Real.log_le_log hn (by exact_mod_cast hN'.le : (N:ℝ) ≤ ↑(P.s.B^(k+1)))
  rw [P.s.B_power,Nat.cast_pow,Real.log_pow] at hu
  rw [keep,Nat.cast_pow,Real.log_pow,Nat.cast_mul,Nat.cast_sub (by unfold E; have := P.s.rate_pos; have := P.u.rate_pos; omega)]
  push_cast at hu ⊢
  have he : c / ((P.E:ℝ)-7-c) < k := hj.trans_le (by exact_mod_cast (show j ≤ k by omega))
  rw [div_lt_iff₀ hc] at he
  unfold c at he
  linarith only [mul_le_mul_of_nonneg_left hu ha,
    mul_lt_mul_of_pos_right he (Real.log_pos (by norm_num : (1:ℝ) < 2))]

theorem growth {α : ℝ} (h : P.Rate α) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ n, sumRep A n ≤ 2*P.s.g) ∧
      ∀ᶠ N : ℕ in atTop, (N:ℝ)^α ≤ ((box A N).card : ℝ) := by
  obtain ⟨A,hc,hA⟩ := P.shell_theorem
  obtain ⟨j,hj,he⟩ := P.eventual_rate h
  refine ⟨A,P.shell_infinite hA,hc,?_⟩
  filter_upwards [eventually_ge_atTop (P.s.B^j)] with N hN
  obtain ⟨k,hk,hl,hu⟩ := P.s.bracket hN
  exact (he _ hk _ hl hu).trans (by exact_mod_cast hA _ (hj.trans hk) _ hl)

end Erdos749.Coupled.Plan
