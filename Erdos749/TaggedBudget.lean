import Erdos749.TaggedBatches

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Tagged.Scheme

/-! The second balance converts a full-pool fibre moment into an
exponentially summable deletion budget on every finite horizon. -/

variable (s : Scheme) {k l N : ℕ}

def cutoff := s.start+s.cost^s.g
def keep (k : ℕ) := 2^((s.e-2)*k)
def eraseList (w : s.Table) (d : s.Assignment) (k : ℕ) :=
  ((range k).filter (s.Active k)).biUnion fun l => s.marks w d k l

lemma keep_pos (k) : 0 < s.keep k := by unfold keep; positivity

lemma cutoff_ge : 16 ≤ s.cutoff := by unfold cutoff start; omega

lemma cost_small (hk : s.cutoff ≤ k) : s.cost^s.g ≤ 2^k := by
  exact le_trans (show s.cost^s.g ≤ k by unfold cutoff at hk; omega) Nat.lt_two_pow_self.le

lemma scale_bound (hk : s.cutoff ≤ k) (h : s.Active k l) :
    2^(s.e*(k+l)) * s.cost^s.g * 2^(2*k) ≤ s.keep k * s.T^((k+l)*s.g) := by
  have he := s.second_balance (by have := s.cutoff_ge; omega) h
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (s.cost_small hk)))
  rw [keep,T_power,← pow_add,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by norm_num)
  rw [Nat.sub_mul,mul_add]
  have := Nat.mul_le_mul_right k s.rate_pos
  omega

lemma mark_budget (hk : s.cutoff ≤ k) (hl : l < k) (hN : k ≤ N) (h : s.Active k l) :
    (∑ a : s.Options N, (s.marks (s.extend a.1) (s.fill a.2) k l).card) *
      2^(2*k) ≤ Fintype.card (s.Options N) * s.keep k := by
  apply le_of_mul_le_mul_right _ (pow_pos s.T_pos ((k+l)*s.g))
  rw [mul_right_comm]
  apply le_trans (Nat.mul_le_mul_right _ (s.mark_total hl hN h))
  rw [mul_right_comm,mul_comm _ (Fintype.card _),mul_assoc (Fintype.card _)]
  exact Nat.mul_le_mul_left _ (s.scale_bound hk h)

lemma erase_bound (hk : s.cutoff ≤ k) (hN : k ≤ N) :
    (∑ a : s.Options N, (s.eraseList (s.extend a.1) (s.fill a.2) k).card) *
      2^k ≤ Fintype.card (s.Options N) * s.keep k := by
  let L := (range k).filter (s.Active k)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^k)
  rw [mul_assoc,← pow_add,← two_mul]
  have he (a : s.Options N) : (s.eraseList (s.extend a.1) (s.fill a.2) k).card ≤
      ∑ l ∈ L, (s.marks (s.extend a.1) (s.fill a.2) k l).card := card_biUnion_le
  apply le_trans (Nat.mul_le_mul_right _ (sum_le_sum (fun a _ => he a)))
  rw [sum_comm,Finset.sum_mul]
  apply le_trans (sum_le_sum (fun l hl =>
    s.mark_budget hk (mem_range.mp (mem_filter.mp hl).1) hN (mem_filter.mp hl).2))
  rw [sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ ((card_filter_le _ _).trans (by rw [card_range]; exact
    Nat.lt_two_pow_self.le))

end Erdos749.Tagged.Scheme
