import Erdos749.OrchardFar

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {A B I : Type} [Zero B] {E : Finset I} {X : Finset A} {R : Finset B}
  {K m : ℕ} {key : I → A} {mark : I → B} {f g : A → B}

/-- A candidate prescribes a table entry at its key. -/
def hits (E : Finset I) (key : I → A) (mark : I → B) (f : A → B) :=
  E.filter fun i => f (key i) = mark i

omit [Zero B] in
lemma in_hits {i : I} : i ∈ hits E key mark f ↔ i ∈ E ∧ f (key i) = mark i := mem_filter

structure SmallKeys (E : Finset I) (key : I → A) (mark : I → B)
    (X : Finset A) (R : Finset B) (K : ℕ) : Prop where
  live : ∀ i ∈ E, key i ∈ X
  short : E.card ≤ K * R.card
  width : ∀ f ∈ tables X R, ∀ V ⊆ hits E key mark f, Fixed V key → V.card ≤ K

namespace SmallKeys

lemma drift (h : SmallKeys E key mark X R K) (hf : f ∈ tables X R)
    {a : A} (he : ∀ j, j ≠ a → f j = g j) :
    (hits E key mark f).card ≤ (hits E key mark g).card + K := by
  let V := hits E key mark f \ hits E key mark g
  have hh (i : I) (hi : i ∈ V) : key i = a := by
    obtain ⟨hl, hr⟩ := mem_sdiff.mp hi
    obtain ⟨hi', hm⟩ := in_hits.mp hl
    by_contra hn
    exact hr (in_hits.mpr ⟨hi', (he _ hn).symm.trans hm⟩)
  have hc := h.width f hf V sdiff_subset (fun x hx y hy => (hh x hx).trans (hh y hy).symm)
  have hu : hits E key mark f ⊆ hits E key mark g ∪ V := by
    intro i hi
    by_cases h : i ∈ hits E key mark g
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hi, h⟩)
  exact (card_le_card hu).trans ((card_union_le _ _).trans (Nat.add_le_add_left hc _))

/-- Freeing one forced key costs a factor of the alphabet size and changes
the number of surviving candidates by at most one key's capacity. -/
theorem perturb (h : SmallKeys E key mark X R K) {i : I} (hi : i ∈ E) (m : ℕ) :
    (∑ f ∈ tables X R with f (key i) = mark i, ((hits E key mark f).card + 1) ^ m)
      * R.card ≤ (K + 1) ^ m * ∑ f ∈ tables X R, ((hits E key mark f).card + 1) ^ m := by
  let Y := (tables X R).filter fun f => f (key i) = mark i
  let bump (z : (A → B) × B) : A → B := Function.update z.1 (key i) z.2
  have he (z : (A → B) × B) : ∀ j, j ≠ key i → z.1 j = bump z j := by
    intro j hj
    simp [bump, hj]
  have hinj : Set.InjOn bump ↑(Y ×ˢ R) := by
    intro z hz z' hz' h'
    have hz1 := (mem_filter.mp (mem_product.mp hz).1).2
    have hz2 := (mem_filter.mp (mem_product.mp hz').1).2
    apply Prod.ext
    · ext j
      by_cases hj : j = key i
      · rw [hj, hz1, hz2]
      rw [he z j hj, he z' j hj, h']
    simpa [bump] using congrFun h' (key i)
  have him : (Y ×ˢ R).image bump ⊆ tables X R := by
    intro g hg
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hg
    obtain ⟨hf, hr⟩ := mem_product.mp hz
    obtain ⟨hh, ht⟩ := tables_mem.mp (mem_filter.mp hf).1
    rw [tables_mem]
    constructor
    · intro a ha
      by_cases e : a = key i
      · simpa [e, bump] using hr
      rw [← he z a e]
      exact hh _ ha
    intro a ha
    rw [← he z a (fun e => ha (e.symm ▸ h.live i hi))]
    exact ht _ ha
  have hh : (∑ z ∈ Y ×ˢ R, ((hits E key mark z.1).card + 1) ^ m) ≤
      ∑ g ∈ tables X R, (K + 1) ^ m * ((hits E key mark g).card + 1) ^ m := by
    refine sum_le_sum_of_injOn bump hinj him ?_ (fun _ _ _ => Nat.zero_le _)
    intro z hz
    have hz' := (mem_filter.mp (mem_product.mp hz).1).1
    have hd := h.drift hz' (he z)
    rw [← mul_pow]
    apply Nat.pow_le_pow_left
    nlinarith
  rw [← Finset.mul_sum, sum_product] at hh
  rw [Finset.sum_mul]
  simpa only [Y, sum_const, smul_eq_mul, ← Finset.mul_sum, mul_comm R.card] using hh

end SmallKeys

end Erdos749.Orchard
