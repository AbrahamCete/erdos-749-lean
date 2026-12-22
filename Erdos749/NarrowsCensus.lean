import Erdos749.NarrowsTrials

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Narrows
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

section
variable {ι Ω : Type} [Fintype ι] [Fintype Ω] [DecidableEq ι]

def confirm (S : Finset ι) (B : Finset Ω) : Finset (ι → Ω) :=
  Fintype.piFinset (fun i => if i ∈ S then B else univ)

lemma confirm_mem {S : Finset ι} {B : Finset Ω} {f : ι → Ω} (h : ∀ i ∈ S, f i ∈ B) :
    f ∈ confirm S B := by
  apply Fintype.mem_piFinset.mpr
  intro i
  split
  · exact h i ‹_›
  exact mem_univ _

lemma confirm_cost (S : Finset ι) {B : Finset Ω} (h : 2^g * B.card ≤ Fintype.card Ω) :
    2^(g*S.card) * (confirm S B).card ≤ Fintype.card (ι → Ω) := by
  have he : 2^(g*S.card) = ∏ i : ι, if i ∈ S then (2:ℕ)^g else 1 := by
    conv_rhs => rw [← prod_filter,show univ.filter (· ∈ S) = S by ext; simp,prod_const]
    rw [pow_mul]
  rw [he,confirm,Fintype.card_piFinset,← prod_mul_distrib,Fintype.card_fun,
    ← card_univ (α:=ι),← prod_const]
  refine prod_le_prod fun i _ => ?_
  split
  · exact h
  rw [one_mul,card_univ]

variable [DecidableEq Ω]

def winners (A : Finset ι) (B : Finset Ω) (f : ι → Ω) :=
  A.filter fun i => f i ∈ B

def overload (A : Finset ι) (B : Finset Ω) (t : ℕ) :=
  univ.filter fun f : ι → Ω => t ≤ (winners A B f).card

lemma overload_count (A : Finset ι) {B : Finset Ω} (h : 2^g * B.card ≤ Fintype.card Ω) (t : ℕ) :
    2^(g*t) * (overload A B t).card ≤ A.card^t * Fintype.card (ι → Ω) := by
  have hs : overload A B t ⊆ (powersetCard t A).biUnion (fun S => confirm S B) := by
    intro f hf
    obtain ⟨S,hu,hc⟩ := exists_subset_card_eq (mem_filter.mp hf).2
    exact mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨hu.trans (filter_subset _ _),hc⟩,
      confirm_mem (fun _ hi => (mem_filter.mp (hu hi)).2)⟩
  apply (Nat.mul_le_mul_left _ ((card_le_card hs).trans card_biUnion_le)).trans
  rw [mul_sum]
  apply le_trans (b := ∑ _S ∈ powersetCard t A, Fintype.card (ι → Ω))
  · apply Finset.sum_le_sum
    intro S hS
    simpa only [(mem_powersetCard.mp hS).2] using confirm_cost S h
  rw [sum_const,smul_eq_mul,card_powersetCard]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_pow ..)

lemma overload_small {A : Finset ι} {B : Finset Ω} (ha : A.card ≤ 2^b)
    (hb : 2^g * B.card ≤ Fintype.card Ω) (hc : r+b*t ≤ g*t) :
    2^r * (overload A B t).card ≤ Fintype.card (ι → Ω) := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < ((2:ℕ)^b)^t)
  rw [← mul_assoc, mul_comm _ (2^r),← pow_mul,← pow_add]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hc)).trans
    ((overload_count A hb t).trans (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left ha t).trans (pow_mul _ _ _).symm.le)))

end

lemma multiply_union {ι Ω : Type} [DecidableEq Ω] (S : Finset ι) (D : ι → Finset Ω)
    (h : ∀ i ∈ S, a*(D i).card ≤ b) :
    a*(S.biUnion D).card ≤ S.card*b := by
  apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
  rw [mul_sum]
  exact (Finset.sum_le_sum h).trans (by rw [sum_const,smul_eq_mul])

lemma marks (n : ℕ) : Fintype.card (Mark n) = 2*copies n := by simp [Mark,Tags]

lemma tiny_marks (h : Mature n) : Fintype.card (Mark n) ≤ 2^n := by
  rw [marks]
  apply (Nat.mul_le_mul_left _ (copies_le h)).trans
  rw [purse,← pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  have := bits_cap h
  have hh := h.narrow
  have := pitch_pos n
  norm_num at hh
  omega

lemma scale_reserve (hn : Mature n) : n ≤ pitch n * purse n := by
  apply (pitch_lower n).le.trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  have := hn.slow
  unfold bits
  omega

lemma net_reserve (hn : Mature n) (hd : Long l n) :
    6*n + leakage l n*purse n ≤ gain l n*purse n := by
  have hh : 6*pitch n + leakage l n ≤ gain l n := by
    unfold leakage gain
    unfold Long at hd
    norm_num at hd ⊢
    omega
  apply (Nat.add_le_add_right (Nat.mul_le_mul_left _ (scale_reserve hn)) _).trans
  rw [← mul_assoc,← Nat.add_mul]
  exact Nat.mul_le_mul_right _ hh

end Erdos749.Narrows
