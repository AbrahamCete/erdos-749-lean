import Erdos749.FaultErase

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Fault
open Packets

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}
variable {A : Set ℕ} {R : Lists}

lemma report (A : Set ℕ) (R : Lists) (n : ℕ) :
    (box (A \ remain A R) (4^n)).card ≤
    (box A (4^(n/2))).card + ∑ i ∈ Ioc (n/2) n, (detections A R i).card := by
  refine le_trans (card_le_card ?_) ((card_union_le ..).trans
    (Nat.add_le_add_left (card_biUnion_le (t:=detections A R)) _))
  intro x hx
  obtain ⟨hl,ha,hh⟩ := mem_box.mp hx
  by_cases hv : x < 4^(n/2)
  · exact mem_union_left _ (mem_box.mpr ⟨hv,ha⟩)
  have he : x ∈ flagged R := Classical.byContradiction fun he => hh ⟨ha,he⟩
  obtain ⟨i,hi,hu,hw⟩ := he
  have h₁ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 4)).mp (hi.trans_lt hl)
  have h₂ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 4)).mp
    ((le_of_not_gt hv).trans_lt hu)
  exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_Ioc.mpr ⟨h₂,by omega⟩,
    bank_mem.mpr ⟨hw,mem_box.mpr ⟨hu,ha⟩⟩⟩)

lemma times_two (n : ℕ) : ∑ i ∈ range n, 2^i ≤ 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ];omega

/-- Prefix estimate after deleting all hits of the allowed lists on
their own shell. No positive-density assumption is used. -/
theorem removed (hc : ∀ t, sumRep A t ≤ C) (hr : Allowed C R)
    (hn : 2*2^depth C ≤ n) :
    2^(n/constant C)*(box (A \ remain A R) (4^n)).card ≤ (C+5)*2^n := by
  have hz : 2 ≤ constant C := by
    have := Nat.one_le_pow (depth C) 2 (by decide)
    unfold constant;omega
  have he : n/constant C+n/2 ≤ n := by
    have : n/constant C ≤ n/2 := Nat.div_le_div_left hz (by decide : 0 < 2)
    omega
  have hp : 2^(n/constant C)*(box A (4^(n/2))).card ≤ (C+1)*2^n := by
    apply (Nat.mul_le_mul_left _ (raw hc _)).trans
    rw [mul_left_comm,← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)
  have hq : 2^(n/constant C)*(∑ i ∈ Ioc (n/2) n, (detections A R i).card) ≤ 4*2^n := by
    rw [mul_sum]
    refine le_trans (sum_le_sum (fun i (hi : i ∈ Ioc (n/2) n) =>
      segment_price hc hr hn (mem_Ioc.mp hi).1)) ?_
    rw [← mul_sum]
    have hh : Ioc (n/2) n ⊆ range (n+1) :=
      fun i hi => mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hi).2)
    apply (Nat.mul_le_mul_left 2 ((sum_le_sum_of_subset_of_nonneg hh
      (fun _ _ _ => Nat.zero_le _)).trans (times_two (n+1)))).trans
    rw [pow_succ];omega
  apply (Nat.mul_le_mul_left _ (report A R n)).trans
  rw [mul_add]
  exact (Nat.add_le_add hp hq).trans_eq (by ring)

theorem debit (hc : ∀ t, sumRep A t ≤ C) (hr : Allowed C R)
    (hn : 2*2^depth C ≤ n) :
    2^(n/constant C)*Grove.debit A (remain A R) (4^n) ≤ (C+5)*(C+1)*4^n := by
  rw [Grove.debit,← mul_assoc]
  refine (Nat.mul_le_mul (removed hc hr hn) (raw hc n)).trans_eq ?_
  rw [mul_mul_mul_comm,← sq,← pow_mul,mul_comm n,pow_mul 2 2 n]
  rfl

end Erdos749.Fault
