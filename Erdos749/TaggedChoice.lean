import Erdos749.TaggedBudget

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Tagged.Scheme

variable (s : Scheme) {k N : ℕ}

instance tags_nonzero : NeZero s.T := ⟨s.T_pos.ne'⟩

def excess (N k : ℕ) :=
  univ.filter fun a : s.Options N =>
    s.cutoff ≤ k ∧ s.keep k ≤ (s.eraseList (s.extend a.1) (s.fill a.2) k).card

lemma markov (hn : k ≤ N) : (s.excess N k).card * 2^k ≤ Fintype.card (s.Options N) := by
  by_cases hk : s.cutoff ≤ k
  · have he : (s.excess N k).card * s.keep k ≤
        ∑ a : s.Options N, (s.eraseList (s.extend a.1) (s.fill a.2) k).card := by
      calc
        _ = ∑ _w ∈ s.excess N k, s.keep k := by simp
        _ ≤ ∑ a ∈ s.excess N k, (s.eraseList (s.extend a.1) (s.fill a.2) k).card :=
          sum_le_sum fun _ hw => (mem_filter.mp hw).2.2
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    apply le_of_mul_le_mul_right _ (s.keep_pos k)
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ he).trans (s.erase_bound hk hn)
  · simp [excess,hk]

lemma excess_sum (h : k ≤ N+1) :
    (∑ i ∈ Ico k (N+1), (s.excess N i).card) * 2^k < 2 * Fintype.card (s.Options N) := by
  induction h using Nat.decreasingInduction with
  | self =>
    rw [Ico_self,sum_empty,zero_mul]
    exact Nat.mul_pos (by norm_num) Fintype.card_pos
  | of_succ k hk ih =>
    have he : Ico k (N+1) = insert k (Ico (k+1) (N+1)) := by ext i; simp; omega
    rw [he,sum_insert (by simp),add_mul]
    rw [pow_succ,← mul_assoc] at ih
    have := s.markov (show k ≤ N by omega)
    omega

theorem finite_choice (N : ℕ) :
    ∃ w : s.Table, ∃ d : s.Assignment,
      ∀ k ≥ s.cutoff, k ≤ N → (s.eraseList w d k).card < s.keep k := by
  let S := (Ico 1 (N+1)).biUnion (s.excess N)
  have he : S.card < (univ : Finset (s.Options N)).card := by
    rw [card_univ]
    apply lt_of_le_of_lt card_biUnion_le
    have := s.excess_sum (show 1 ≤ N+1 by omega)
    rw [pow_one] at this
    omega
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card he
  refine ⟨s.extend a.1,s.fill a.2,?_⟩
  intro k hk hn
  by_contra! h
  have := s.cutoff_ge
  exact ha (mem_biUnion.mpr ⟨k,mem_Ico.mpr (by omega),mem_filter.mpr ⟨mem_univ _,hk,h⟩⟩)

def saved (w : s.Table) (d : s.Assignment) (k : ℕ) := s.shell k \ s.eraseList w d k

theorem saved_many {w : s.Table} {d : s.Assignment} (hk : s.cutoff ≤ k)
    (hw : (s.eraseList w d k).card < s.keep k) : s.keep k ≤ (s.saved w d k).card := by
  have h₂ : s.keep k*2 ≤ (s.shell k).card := by
    apply le_trans _ ((s.selected k).many (by unfold cutoff at hk; omega))
    rw [keep,← pow_succ]
    apply Nat.pow_le_pow_right (by norm_num)
    have := s.cutoff_ge
    have := Nat.mul_le_mul_right k s.rate_pos
    rw [Nat.sub_mul,Nat.sub_mul]
    omega
  have ht := card_le_card_sdiff_add_card (s := s.shell k) (t := s.eraseList w d k)
  unfold saved
  omega

end Erdos749.Tagged.Scheme
