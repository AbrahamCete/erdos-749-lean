import Erdos749.CoupledRepairBudget
import Erdos749.CoupledMarks

open Finset Real Erdos749.Tagged Erdos749.Tagged.Scheme
open scoped Classical
noncomputable section
namespace Erdos749.Coupled.Plan

/-! A union bound over two kinds of failure and every shell. No
independence of the two kinds of failure is assumed. -/

variable (P : Plan) {k N : ℕ}

lemma tail_bound {X : Type} [Fintype X] (q : ℕ) (hq : 0 < q)
    (f : X → ℕ) (hh : (∑ x, f x)*2^(2*k) ≤ Fintype.card X*q) :
    ((univ : Finset X).filter fun a => q ≤ f a).card * 2^(2*k) ≤ Fintype.card X := by
  let S := (univ : Finset X).filter fun a => q ≤ f a
  have he : S.card*q ≤ ∑ a : X, f a := by
    calc
      _ = ∑ _w ∈ S, q := by simp
      _ ≤ ∑ a ∈ S, f a := sum_le_sum fun _ hw => (mem_filter.mp hw).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  apply le_of_mul_le_mul_right _ hq
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right _ he).trans hh

def excess (N k : ℕ) :=
  if P.start ≤ k then
    ((univ : Finset (P.Options N)).filter fun a =>
      P.keep k ≤ (P.eraseList (P.s.extend a.1) (P.fill a.2) k).card) ∪
    ((univ : Finset (P.Options N)).filter fun a =>
      P.auxKeep k ≤ (P.damaged (P.s.extend a.1) k).card)
  else ∅

lemma markov (hn : k ≤ N) : (P.excess N k).card * 2^k ≤ Fintype.card (P.Options N) := by
  by_cases hk : P.start ≤ k
  · have h₁ := tail_bound _ (P.keep_pos k) _ (P.main_budget hk hn)
    have h₂ := tail_bound _ (P.aux_pos k) _ (P.damage_budget hk hn)
    rw [excess,ite_eq_left hk]
    apply le_trans (Nat.mul_le_mul_right _ (card_union_le _ _))
    apply le_of_mul_le_mul_right _ (by norm_num : 0 < (2:ℕ))
    rw [mul_assoc,← pow_succ]
    have hm : (2:ℕ)^(k+1) ≤ 2^(2*k) := Nat.pow_le_pow_right (by norm_num)
      (by have := P.start_ge; omega)
    apply le_trans (Nat.mul_le_mul_left _ hm)
    rw [add_mul,mul_two]
    exact Nat.add_le_add h₁ h₂
  · simp [excess,hk]

lemma excess_sum (h : k ≤ N+1) :
    (∑ i ∈ Ico k (N+1), (P.excess N i).card) * 2^k < 2 * Fintype.card (P.Options N) := by
  induction h using Nat.decreasingInduction with
  | self =>
    rw [Ico_self,sum_empty,zero_mul]
    exact Nat.mul_pos (by norm_num) Fintype.card_pos
  | of_succ k hk ih =>
    have he : Ico k (N+1) = insert k (Ico (k+1) (N+1)) := by ext i; simp; omega
    rw [he,sum_insert (by simp),add_mul]
    rw [pow_succ,← mul_assoc] at ih
    have := P.markov (show k ≤ N by omega)
    omega

theorem finite_choice (N : ℕ) :
    ∃ w : P.s.Table, ∃ d : P.Assignment, ∀ k ≥ P.start, k ≤ N →
      (P.eraseList w d k).card < P.keep k ∧ (P.damaged w k).card < P.auxKeep k := by
  let S := (Ico 1 (N+1)).biUnion (P.excess N)
  have he : S.card < (univ : Finset (P.Options N)).card := by
    rw [card_univ]
    apply lt_of_le_of_lt card_biUnion_le
    have := P.excess_sum (show 1 ≤ N+1 by omega)
    rw [pow_one] at this
    omega
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card he
  refine ⟨P.s.extend a.1,P.fill a.2,?_⟩
  intro k hk hn
  have ht := P.start_ge
  have hh : a ∉ P.excess N k :=
    fun h => ha (mem_biUnion.mpr ⟨k,mem_Ico.mpr (by omega),h⟩)
  simpa [excess,hk] using hh

def stock (w : P.s.Table) (d : P.Assignment) (k : ℕ) :=
  (P.s.shell k ×ˢ P.clean w k).image fun t => P.point d k t.1 t.2

def saved (w : P.s.Table) (d : P.Assignment) (k : ℕ) := P.stock w d k \ P.eraseList w d k

lemma stock_card (w d k) :
    (P.stock w d k).card = (P.s.shell k).card * (P.clean w k).card := by
  rw [stock,card_image_of_injOn,card_product]
  rintro ⟨p,a⟩ hp ⟨q,b⟩ hq he
  have hh : p = q := congrArg (fun z : P.s.Point k => z.1) he
  subst q
  exact Prod.ext rfl (P.point_inj (P.clean_sub w k (mem_product.mp hp).2)
    (P.clean_sub w k (mem_product.mp hq).2) he)

theorem saved_many {w : P.s.Table} {d : P.Assignment} (hk : P.start ≤ k)
    (h : (P.eraseList w d k).card < P.keep k ∧ (P.damaged w k).card < P.auxKeep k) :
    P.keep k ≤ (P.saved w d k).card := by
  have h₂ : P.keep k*2 ≤ (P.stock w d k).card := by
    rw [P.stock_card]
    have hs : P.s.start ≤ k := by unfold start Scheme.cutoff at hk; omega
    apply le_trans _ (Nat.mul_le_mul ((P.s.selected k).many hs) (P.clean_many hk h.2))
    rw [keep,auxKeep,← pow_succ,← pow_add]
    apply Nat.pow_le_pow_right (by norm_num)
    have := P.start_ge
    have := Nat.mul_le_mul_right k P.s.rate_pos
    have := Nat.mul_le_mul_right k P.u.rate_pos
    unfold E
    rw [Nat.sub_mul,Nat.sub_mul,Nat.sub_mul,add_mul]
    omega
  have ht := card_le_card_sdiff_add_card (s := P.stock w d k) (t := P.eraseList w d k)
  unfold saved
  omega

end Erdos749.Coupled.Plan
