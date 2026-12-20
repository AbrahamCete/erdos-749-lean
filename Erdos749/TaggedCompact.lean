import Erdos749.TaggedSequence

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Tagged.Scheme

/-! Take the binary limit of good finite horizons. This keeps the cap
at *every* target as well as a lower count at *every* large shell. -/

open AdditiveCombinatorics Filter
variable (s : Scheme)

theorem shell_theorem : ∃ A : Set ℕ, (∀ n, sumRep A n ≤ 2*s.g) ∧
    ∀ k ≥ s.cutoff, ∀ N ≥ s.B^k, s.keep k ≤ (box A N).card := by
  choose F hF using s.finite_set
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

lemma B_gt (k : ℕ) : k < s.B^k := by
  rw [s.B_power]
  apply lt_of_le_of_lt _ (Nat.lt_two_pow_self (n := (s.h+s.t+5)*k))
  nlinarith

lemma bracket {j N : ℕ} (h : s.B^j ≤ N) : ∃ k ≥ j, s.B^k ≤ N ∧ N < s.B^(k+1) := by
  let P (k : ℕ) := s.B^k ≤ N
  let k := Nat.findGreatest P (N+1)
  have hn : j ≤ N+1 := ((s.B_gt j).le.trans h).trans (by omega)
  have hk : P k := Nat.findGreatest_spec hn h
  have ht : j ≤ k := Nat.le_findGreatest hn h
  have hl : k < N := (s.B_gt k).trans_le hk
  have hh : ¬P (k+1) := Nat.findGreatest_is_greatest (P := P) (n := N+1)
    (Nat.lt_succ_self k) (by omega)
  exact ⟨k,ht,hk,lt_of_not_ge hh⟩

lemma shell_infinite {A : Set ℕ}
    (h : ∀ k ≥ s.cutoff, ∀ N ≥ s.B^k, s.keep k ≤ (box A N).card) : A.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  let k := n+s.cutoff
  have hk : s.cutoff ≤ k := by unfold k; omega
  by_contra! hh
  have he : box A (s.B^k) ⊆ range (n+1) := fun i hi =>
    mem_range.mpr (Nat.lt_succ_iff.mpr (hh i (mem_box.mp hi).2))
  have hb := card_le_card he
  rw [card_range] at hb
  have hl : k < s.keep k := by
    apply lt_of_le_of_lt _ (Nat.lt_two_pow_self (n := (s.e-2)*k))
    exact Nat.le_mul_of_pos_left _ (by have := s.rate_pos; omega)
  have ht := h k hk (s.B^k) le_rfl
  unfold k at *
  have := s.cutoff_ge
  omega

end Erdos749.Tagged.Scheme
