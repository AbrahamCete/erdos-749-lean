import Erdos749.ShearCandidates

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Shear

/-! The three-pair alteration. A charge erases the first large
prime of a triple, not the entire value of the sum. -/

variable {k l N : ℕ}

def trouble (w : Table) (k l : ℕ) (T : Triple) :=
  upper w k l T.1.1 T.2.1.1 T.2.2.1

def charged (w : Table) (k l : ℕ) :=
  (candidates k l).filter (trouble w k l)

def eraseList (w : Table) (k : ℕ) :=
  (Icc 256 k).biUnion fun l => (charged w k l).image (fun T => T.1.1)

def saved (w : Table) (k : ℕ) := shell k \ eraseList w k

lemma bad_minor {u v w : Links} (hl : 256 ≤ l) (h : (u,v,w) ∈ candidates k l) :
    ∃ i < l, ∃ j < l, minor u.1 v.1 w.1 i j ≠ 0 := by
  obtain ⟨hu,hv,hw,hd⟩ := candidate_iff.mp h
  obtain ⟨hv',h₁⟩ := mem_filter.mp hv
  obtain ⟨hw',h₂⟩ := mem_filter.mp hw
  change u.2 ≠ v.2 ∧ u.2 ≠ w.2 ∧ v.2 ≠ w.2 at hd
  obtain ⟨i,hi,j,hj,he⟩ := minor_exists hl (mem_product.mp hu).2 (mem_product.mp hv').2
    (mem_product.mp hw').2 hd.1 hd.2.1 hd.2.2
  exact ⟨i,hi,j,hj,by rwa [minor_transfer h₁ h₂ hi hj]⟩

lemma one_triple (hn : k ≤ N) (hl : 256 ≤ l) (h : l ≤ k) (T : Triple)
    (ht : T ∈ candidates k l) :
    (univ.filter fun w : Draw N => trouble (extend w) k l T).card * res k ^ 2 ≤
      Fintype.card (Draw N) * (2^(4*k) * res l ^ 2) := by
  have he : (univ.filter fun w : Draw N => trouble (extend w) k l T) =
      event N k l T.1.1 T.2.1.1 T.2.2.1 := by
    ext w
    rw [mem_filter,event_iff hn]
    exact and_iff_right (mem_univ _)
  rw [he]
  obtain ⟨s,hs,t,ht',hm⟩ := bad_minor hl ht
  exact hash_saving hn h hs ht' hm

lemma double_count (N k l : ℕ) :
    ∑ w : Draw N, (charged (extend w) k l).card =
      ∑ T ∈ candidates k l, (univ.filter fun w : Draw N => trouble (extend w) k l T).card := by
  simp only [charged,card_filter]
  rw [sum_comm]

lemma charge_bound (hn : k ≤ N) (hl : 256 ≤ l) (h : l ≤ k) :
    (∑ w : Draw N, (charged (extend w) k l).card) * 2^(2*k) ≤
      Fintype.card (Draw N) * quota k := by
  have hk := hl.trans h
  rw [double_count]
  rcases (candidates k l).eq_empty_or_nonempty with h₀|hs
  · simp [h₀]
  have hp := width_pos hk hl hs
  have he := sum_le_sum (s := candidates k l) (one_triple hn hl h)
  rw [← sum_mul, sum_const,smul_eq_mul] at he
  have hb : res l ≤ 2*roof k*roof l := by
    apply le_of_not_gt
    intro ht
    rw [width,Nat.div_eq_of_lt ht] at hp
    omega
  have hm := Nat.mul_le_mul_right (2^(6*k)) (candidate_card hk hl hp)
  have hc := hm.trans (scale_budget hk hl hb)
  apply le_of_mul_le_mul_right _ (by have := res_pos k; positivity : 0 < res k ^ 2)
  rw [mul_right_comm _ (2^(2*k))]
  apply le_trans (Nat.mul_le_mul_right _ he)
  have hh := Nat.mul_le_mul_left (Fintype.card (Draw N)) hc
  rw [show (2:ℕ)^(6*k) = 2^(4*k)*2^(2*k) by rw [← pow_add]; congr 1; omega] at hh
  exact le_trans (le_of_eq (by ring : _ =
      Fintype.card (Draw N)*((candidates k l).card*res l^2*(2^(4*k)*2^(2*k)))))
    (le_trans hh (le_of_eq (by ring)))

lemma erase_bound (hn : k ≤ N) :
    (∑ w : Draw N, (eraseList (extend w) k).card) * 2^k ≤ Fintype.card (Draw N) * quota k := by
  have hh (w : Draw N) :
      (eraseList (extend w) k).card ≤ ∑ l ∈ Icc 256 k, (charged (extend w) k l).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  have he := sum_le_sum (s := univ) (fun w _ => hh w)
  rw [sum_comm] at he
  have hx := sum_le_sum (s := Icc 256 k) (fun l hl =>
    charge_bound hn (mem_Icc.mp hl).1 (mem_Icc.mp hl).2)
  rw [← sum_mul, sum_const, smul_eq_mul, Nat.card_Icc] at hx
  have hs : k+1-256 ≤ 2^k := by have := Nat.lt_two_pow_self (n := k); omega
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^k)
  rw [mul_assoc, ← pow_add, ← two_mul]
  exact ((Nat.mul_le_mul_right _ he).trans hx).trans
    ((Nat.mul_le_mul_right _ hs).trans_eq (mul_comm _ _))

end Erdos749.Shear
