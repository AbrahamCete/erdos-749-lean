import Erdos749.CascadeSequence

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade

/-! A common finite-horizon interface for geometric schedules. -/

variable {C L b e : ℕ}

theorem binary_limit {B W : ℕ → ℕ}
    (h : ∀ M, ∃ A : Set ℕ, (∀ t, sumRep A t ≤ C) ∧
      ∀ k ≥ L, k ≤ M → W k ≤ (Erdos749.box A (B k)).card) :
    ∃ A : Set ℕ, (∀ t, sumRep A t ≤ C) ∧
      ∀ k ≥ L, ∀ N ≥ B k, W k ≤ (Erdos749.box A N).card := by
  choose F hF using h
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
    obtain ⟨hi,h⟩ := Erdos749.mem_box.mp hi
    exact Erdos749.mem_box.mpr ⟨hi.trans_le hN,(hb i (by omega)).mp h⟩

lemma bracket (hb : 1 ≤ b) {j N : ℕ} (h : 2^(b*j) ≤ N) :
    ∃ k ≥ j, 2^(b*k) ≤ N ∧ N < 2^(b*(k+1)) := by
  let P (k : ℕ) := 2^(b*k) ≤ N
  let k := Nat.findGreatest P (N+1)
  have he (i) : i < 2^(b*i) := (Nat.le_mul_of_pos_left i hb).trans_lt Nat.lt_two_pow_self
  have hn : j ≤ N+1 := ((he j).le.trans h).trans (by omega)
  have hk : P k := Nat.findGreatest_spec hn h
  have ht : j ≤ k := Nat.le_findGreatest hn h
  have hl : k < N := (he k).trans_le hk
  have hh : ¬P (k+1) := Nat.findGreatest_is_greatest (P := P) (n := N+1)
    (Nat.lt_succ_self k) (by omega)
  exact ⟨k,ht,hk,lt_of_not_ge hh⟩

lemma grows {A : Set ℕ} (hb : 1 ≤ b)
    (h : ∀ k ≥ L, ∀ N ≥ 2^(b*k), 2^(e*k) ≤ (Erdos749.box A N).card)
    {α : ℝ} (he : α*b < e) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^α ≤ ((Erdos749.box A N).card : ℝ) := by
  obtain ⟨j,hj⟩ := exists_nat_gt (α*b/((e:ℝ)-α*b))
  filter_upwards [eventually_ge_atTop (2^(b*(j+L)))] with N hN
  obtain ⟨k,hk,hl,hu⟩ := bracket hb hN
  apply le_trans _ (Nat.cast_le (α := ℝ) |>.mpr (h _ (by omega : L ≤ k) _ hl))
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < 2^(b*k) by positivity).trans_le hl
  have hz : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ 2^(b*k) by exact Nat.one_le_pow _ _ (by decide)).trans hl
  rcases le_total α 0 with ha|ha
  · exact (Real.rpow_le_one_of_one_le_of_nonpos hz ha).trans
      (by exact_mod_cast (show (1:ℕ) ≤ 2^(e*k) by exact Nat.one_le_pow _ _ (by decide)))
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hn α) (by positivity)).mp
  rw [Real.log_rpow hn,Nat.cast_pow,Real.log_pow]
  have hx := Real.log_le_log hn (by exact_mod_cast hu.le : (N:ℝ) ≤ ↑(2^(b*(k+1)):ℕ))
  rw [Nat.cast_pow,Real.log_pow] at hx
  push_cast at hx ⊢
  have hf : α*b/((e:ℝ)-α*b) < k := hj.trans_le (by exact_mod_cast (show j ≤ k by omega))
  rw [div_lt_iff₀ (sub_pos.mpr he)] at hf
  linarith only [mul_le_mul_of_nonneg_left hx ha,
    mul_lt_mul_of_pos_right hf (Real.log_pos (by norm_num : (1:ℝ) < 2))]

theorem geometric_growth (hb : 1 ≤ b) (he : 1 ≤ e)
    (h : ∀ M, ∃ A : Set ℕ, (∀ t, sumRep A t ≤ C) ∧
      ∀ k ≥ L, k ≤ M → 2^(e*k) ≤ (Erdos749.box A (2^(b*k))).card) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ C) ∧
      ∀ α : ℝ, α*b < e →
        ∀ᶠ N : ℕ in atTop, (N:ℝ)^α ≤ ((Erdos749.box A N).card : ℝ) := by
  obtain ⟨A,hc,hA⟩ := binary_limit (B := fun k => 2^(b*k)) (W := fun k => 2^(e*k)) h
  refine ⟨A,?_,hc,fun _ ha => grows hb hA ha⟩
  apply Set.infinite_of_forall_exists_gt
  intro n
  let k := n+L+1
  by_contra! hh
  have hs : Erdos749.box A (2^(b*k)) ⊆ range (n+1) := fun i hi =>
    mem_range.mpr (Nat.lt_succ_iff.mpr (hh i (Erdos749.mem_box.mp hi).2))
  have hz := (hA k (by unfold k; omega) (2^(b*k)) le_rfl).trans (card_le_card hs)
  rw [card_range] at hz
  have hh := (Nat.le_mul_of_pos_left k he).trans_lt Nat.lt_two_pow_self
  unfold k at *
  omega

end Erdos749.Cascade
