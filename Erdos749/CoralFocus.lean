import Erdos749.CoralDebit

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

variable {a b d h i j k l m n p r s t u v w D M N : ℕ}

namespace Pace
variable (q : Pace) {ι : Type} [Fintype ι]

/-- At the critical dimension the extra independent witness per sample
is decisive. Neither target parameters nor level parameters need be generic. -/
theorem focus_root (hd : 0 < d) {c : Slot ι d m → S} (hc : Generic c)
    (b : ι → S) (X : Set S) (offer : ι → S → Finset S) (cost : ι → ℕ)
    (bill : ∀ i, ∀ x ∈ X, (offer i x).card = cost i)
    (hv : ∀ i, ∀ x ∈ X, ∀ z ∈ offer i x, q.value hd c i z = b i)
    (thin : ∀ i, ∀ x ∈ X, {y ∈ X | ¬Disjoint (offer i x) (offer i y)}.Countable)
    (ctx : Finset S) (raw : S → Finset S)
    (small : ∀ x ∈ X, (raw x).card ≤ ∑ i, cost i)
    (recover : ∀ x ∈ X, ∀ L : Subfield S, Radical L →
      (∀ a ∈ ctx, a ∈ L) → (∀ a ∈ raw x, a ∈ L) →
        x ∈ L ∧ ∀ i, ∀ z ∈ offer i x, q.seen d L z)
    (gap : d+1 + Fintype.card ι + ctx.card < N)
    (fit : ∀ i, N * cost i ≤ m) : X.Countable := by
  by_contra hx
  let rel (x y : S) := ∀ i, Disjoint (offer i x) (offer i y)
  have he (x : S) (h : x ∈ X) : {y ∈ X | ¬rel x y}.Countable := by
    refine (Set.countable_iUnion (fun i => thin i x h)).mono ?_
    rintro y ⟨hy,hr⟩
    obtain ⟨i,hi⟩ := not_forall.mp hr
    exact Set.mem_iUnion.mpr ⟨i,hy,hi⟩
  obtain ⟨B,hB,hN,hD,hI,hR⟩ := select hx rel he
    (fun _ _ _ _ h i => (h i).symm) hc.2 N
  let Z (i : ι) := B.biUnion (offer i)
  have hz (i : ι) : (Z i).card = N * cost i := by
    have hh : (↑B : Set S).PairwiseDisjoint (offer i) :=
      fun _ hu _ hv he => hR hu hv he i
    unfold Z
    rw [card_biUnion hh,sum_congr rfl (fun x hx => bill i x (hB hx)),
      sum_const,smul_eq_mul,hN]
  let P := ctx ∪ B.biUnion raw
  have hp : P.card ≤ ctx.card + N * ∑ i, cost i := by
    rw [← hN]
    exact (card_union_le ..).trans (Nat.add_le_add_left
      (card_biUnion_le_card_mul B raw _ (fun x hx => small x (hB hx))) _)
  have H := q.debit hd hc b Z (fun i => (hz i).trans_le (fit i))
    (fun i z h => by
      obtain ⟨x,hx,hz⟩ := mem_biUnion.mp h
      exact hv i x (hB hx) z hz) hI hD P (by
        intro L hr hl
        have hL (x : S) (hx : x ∈ B) := recover x (hB hx) L hr
          (fun a ha => hl _ (mem_union_left _ ha)) (fun a ha => hl _
            (mem_union_right _ (mem_biUnion.mpr ⟨x,hx,ha⟩)))
        refine ⟨fun x hx => (hL x hx).1, ?_⟩
        intro i z h
        obtain ⟨x,hx,hz⟩ := mem_biUnion.mp h
        exact (hL x hx).2 i z hz)
  rw [hN,sum_congr rfl (fun i _ => hz i),← Finset.mul_sum] at H
  omega

theorem focus (hd : 0 < d) {c : Slot ι d m → S} (hc : Generic c)
    (b : ι → S) (X : Set S) (offer : ι → S → Finset S) (cost : ι → ℕ)
    (bill : ∀ i, ∀ x ∈ X, (offer i x).card = cost i)
    (hv : ∀ i, ∀ x ∈ X, ∀ z ∈ offer i x, q.value hd c i z = b i)
    (thin : ∀ i, ∀ x ∈ X, {y ∈ X | ¬Disjoint (offer i x) (offer i y)}.Countable)
    (ctx : Finset S) (raw : S → Finset S)
    (small : ∀ x ∈ X, (raw x).card ≤ ∑ i, cost i)
    (recover : ∀ x ∈ X, ∀ L : Subfield S,
      (∀ a ∈ ctx, a ∈ L) → (∀ a ∈ raw x, a ∈ L) →
        x ∈ L ∧ ∀ i, ∀ z ∈ offer i x, q.seen d L z)
    (gap : d+1 + Fintype.card ι + ctx.card < N)
    (fit : ∀ i, N * cost i ≤ m) : X.Countable := by
  exact q.focus_root hd hc b X offer cost bill hv thin ctx raw small
    (fun x hx L _ => recover x hx L) gap fit

end Pace

end Erdos749.Coral
