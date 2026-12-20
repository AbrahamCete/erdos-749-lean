import Erdos749.CoupledScale

open Finset Real Erdos749.Tagged Erdos749.Tagged.Scheme
open scoped Classical
noncomputable section
namespace Erdos749.Coupled.Plan

/-! Distinct shell indices must orient the auxiliary prime factors.
A geometric truncation makes the lists disjoint without a theorem
on primes in short intervals. -/

variable (P : Plan) {k l : ℕ}

def prune (S : Finset ℕ) (n : ℕ) :=
  (exists_subset_card_eq (min_le_left S.card n)).choose

lemma prune_spec (S : Finset ℕ) (n : ℕ) :
    prune S n ⊆ S ∧ (prune S n).card = min S.card n :=
  (exists_subset_card_eq (min_le_left S.card n)).choose_spec

def capacity (k : ℕ) := 2^((P.u.e-2)*k)
def used : ℕ → Finset ℕ
  | 0 => ∅
  | j+1 => used j ∪ prune (P.u.shell j \ used j) (P.capacity j)

def bins (k : ℕ) := prune (P.u.shell k \ P.used k) (P.capacity k)

lemma bins_spec (k) : P.bins k ⊆ P.u.shell k \ P.used k ∧
    (P.bins k).card = min (P.u.shell k \ P.used k).card (P.capacity k) := prune_spec _ _

lemma bins_sub (k) : P.bins k ⊆ P.u.shell k :=
  (P.bins_spec k).1.trans sdiff_subset

lemma used_step (k) : P.used (k+1) = P.used k ∪ P.bins k := by rw [used,bins]
lemma used_mono : Monotone P.used :=
  monotone_nat_of_le_succ (fun k => by rw [P.used_step]; exact subset_union_left)

lemma separate {a : ℕ} (h : l < k) (ha : a ∈ P.bins k) : a ∉ P.bins l := by
  intro hl
  have hh : a ∈ P.used (l+1) := by rw [P.used_step]; exact mem_union_right _ hl
  exact (mem_sdiff.mp ((P.bins_spec k).1 ha)).2 (P.used_mono h hh)

lemma used_bound (k) : (P.used k).card ≤ P.capacity k := by
  induction k with
  | zero => simp [used]
  | succ k ih =>
    rw [P.used_step]
    apply (card_union_le _ _).trans
    rw [(P.bins_spec k).2]
    apply le_trans (Nat.add_le_add ih (min_le_right _ _))
    rw [← mul_two,capacity,capacity,← pow_succ]
    apply Nat.pow_le_pow_right (by norm_num)
    rw [Nat.mul_succ]
    have := P.u.rate_pos
    omega

lemma many_bins (hk : P.start ≤ k) : P.auxKeep k*2 ≤ (P.bins k).card := by
  have ht := P.u.rate_pos
  have hh := P.start_ge
  have hz := Nat.mul_le_mul_right k ht
  have hs : P.capacity k*2 ≤ (P.u.shell k).card := by
    refine le_trans ?_ ((P.u.selected k).many (by unfold start at hk; omega))
    rw [capacity,← pow_succ]
    apply Nat.pow_le_pow_right (by norm_num)
    rw [Nat.sub_mul,Nat.sub_mul]
    omega
  have he : P.auxKeep k*2 ≤ P.capacity k := by
    rw [auxKeep,capacity,← pow_succ]
    apply Nat.pow_le_pow_right (by norm_num)
    rw [Nat.sub_mul,Nat.sub_mul]
    omega
  rw [(P.bins_spec k).2]
  have := P.used_bound k
  have := card_le_card_sdiff_add_card (s := P.u.shell k) (t := P.used k)
  omega

end Erdos749.Coupled.Plan
