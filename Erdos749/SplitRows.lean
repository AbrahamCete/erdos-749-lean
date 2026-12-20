import Erdos749.SplitPlan

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Split

open Shear
namespace Plan

variable {V : Type} {P : Plan V} {k l N : ℕ}

lemma slope {a b c : ℕ} (h₁ : radius l a = radius l b) (h₂ : radius l a = radius l c)
    (hab : ¬∀ i < l, x i a = x i b)
    (hac : ¬∀ i < l, x i a = x i c)
    (hbc : ¬∀ i < l, x i b = x i c) :
    ∃ i < l, ∃ j < l, minor a b c i j ≠ 0 := by
  push Not at hab
  obtain ⟨i,hi,hu⟩ := hab
  let α := Shear.gap b a i
  let β := Shear.gap c a i
  have hp : α ≠ 0 := by unfold α Shear.gap; omega
  by_contra! h
  have hs (j : ℕ) (hj : j < l) : α*Shear.gap c a j = β*Shear.gap b a j := sub_eq_zero.mp (h i hi j hj)
  have hh : β ≠ 0 := by
    intro hz
    apply hac
    intro j hj
    have := (mul_eq_zero.mp (by simpa [hz] using hs j hj : α*Shear.gap c a j = 0)).resolve_left hp
    unfold Shear.gap at this
    omega
  have hr : β-α ≠ 0 := by
    intro hz
    apply hbc
    intro j hj
    have he := hs j hj
    rw [sub_eq_zero.mp hz] at he
    have := mul_left_cancel₀ hp he
    unfold Shear.gap at this
    omega
  have hq : 0 < ∑ j ∈ range l, Shear.gap b a j ^ 2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_range.mpr hi,sq_pos_of_ne_zero hp⟩
  exact mul_ne_zero (mul_ne_zero hh hr) hq.ne' (sphere_line h₁ h₂ α β hs)

lemma Valid.independent (h : P.Valid) {u v w : V × V} (hl : start ≤ l)
    (ht : (u,v,w) ∈ P.tests k l) :
    ∃ i < l, ∃ j < l, minor (P.word k u.1) (P.word k v.1) (P.word k w.1) i j ≠ 0 := by
  obtain ⟨hu,hv,hw,_,hd⟩ := tests_iff.mp ht
  obtain ⟨hv',h₁⟩ := mem_filter.mp hv
  obtain ⟨hw',h₂⟩ := mem_filter.mp hw
  have ha := (mem_product.mp hu).2
  have hb := (mem_product.mp hv').2
  have hc := (mem_product.mp hw').2
  obtain ⟨i,hi,j,hj,he⟩ := slope (h.common hl _ ha _ hb) (h.common hl _ ha _ hc)
    (fun hx => hd.1 (h.inject hl _ ha _ hb hx)) (fun hx => hd.2.1 (h.inject hl _ ha _ hc hx))
    (fun hx => hd.2.2 (h.inject hl _ hb _ hc hx))
  exact ⟨i,hi,j,hj,by rwa [minor_transfer h₁ h₂ hi hj]⟩

def trouble (P : Plan V) (w : Table) (k l : ℕ) (T : Family V) :=
  upper w k l (P.word k T.1.1) (P.word k T.2.1.1) (P.word k T.2.2.1)

def marked (P : Plan V) (w : Table) (k l : ℕ) :=
  (P.tests k l).filter (P.trouble w k l)

def erase (P : Plan V) (w : Table) (k : ℕ) :=
  (Icc start k).biUnion fun l => (P.marked w k l).image (fun T => T.1.1)

lemma Valid.one (h : P.Valid) (hn : k ≤ N) (hl : start ≤ l) (hkl : l ≤ k) (T : Family V)
    (ht : T ∈ P.tests k l) :
    (univ.filter fun w : Draw N => P.trouble (extend w) k l T).card * Shear.res k ^ 2 ≤
      Fintype.card (Draw N) * (2^(4*k) * Shear.res l ^ 2) := by
  have he : (univ.filter fun w : Draw N => P.trouble (extend w) k l T) =
      event N k l (P.word k T.1.1) (P.word k T.2.1.1) (P.word k T.2.2.1) := by
    ext w
    rw [mem_filter,event_iff hn]
    exact and_iff_right (mem_univ _)
  rw [he]
  obtain ⟨s,hs,t,ht',hm⟩ := h.independent hl ht
  exact hash_saving hn hkl hs ht' hm

lemma Valid.per_pair (h : P.Valid) (hn : k ≤ N) (hl : start ≤ l) (hkl : l ≤ k) :
    (∑ w : Draw N, (P.marked (extend w) k l).card) * 2^(2*k) ≤
      Fintype.card (Draw N) * 2^(P.mass k-20*k) := by
  have hh : ∑ w : Draw N, (P.marked (extend w) k l).card =
      ∑ T ∈ P.tests k l, (univ.filter fun w : Draw N => P.trouble (extend w) k l T).card := by
    simp only [marked,card_filter]
    rw [sum_comm]
  rw [hh]
  rcases (P.tests k l).eq_empty_or_nonempty with h₀|⟨⟨u,v,z⟩,ht⟩
  · simp [h₀]
  have ha := (tests_iff.mp ht).2.2.2.1
  have he := sum_le_sum (s := P.tests k l) (h.one hn hl hkl)
  rw [← sum_mul,sum_const,smul_eq_mul] at he
  have hc := h.cost (hl.trans hkl) hl hkl ha
  apply le_of_mul_le_mul_right _ (by have := Shear.res_pos k; positivity : 0 < Shear.res k ^ 2)
  rw [mul_right_comm _ (2^(2*k))]
  apply le_trans (Nat.mul_le_mul_right _ he)
  have hx := Nat.mul_le_mul_left (Fintype.card (Draw N)) hc
  rw [show (2:ℕ)^(6*k) = 2^(4*k)*2^(2*k) by rw [← pow_add]; congr 1; omega] at hx
  exact le_trans (le_of_eq (by ring : _ =
      Fintype.card (Draw N)*((P.tests k l).card*Shear.res l^2*(2^(4*k)*2^(2*k)))))
    (le_trans hx (le_of_eq (by ring)))

end Plan

end Erdos749.Split
