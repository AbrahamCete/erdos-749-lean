import Erdos749.RelayFreeze

open Finset Real AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Relay

namespace Plan
variable (a : Plan) {p k l L : ℕ} {R : Row p} {τ : Maps} {x y : a.Pairing}

/-- Discard everything frozen, *including in the high sheared rows*.
It is important that this argument compares a single pair of lengths. -/
lemma subtract (hl : l < k) (hf : a.Fits R L k (τ k)) (hg : a.Fits R L l (τ l))
    (hx : x ∈ a.deck R L τ k l) (hy : y ∈ a.deck R L τ k l)
    (he : Same R k l (a.ink τ k l x) (a.ink τ k l y)) :
    Same R k l (a.part τ k l x) (a.part τ k l y) := by
  let s := a.region k l
  obtain ⟨hu,hv⟩ := a.rest_equal hl hf hg hx hy he
  have h₁ : a.key sᶜ k x.1 = a.key sᶜ k y.1 := congrArg (a.core.raw k) hu
  have h₂ : a.key sᶜ l x.2 = a.key sᶜ l y.2 := congrArg (a.core.raw l) hv
  constructor
  · intro j hj
    have hh := he.1 j hj
    simp only [ink,a.isolate τ s,Pi.add_apply,h₁,h₂] at hh
    dsimp only [part]
    exact (by omega : a.project τ s k x.1 j + a.project τ s l x.2 j =
      a.project τ s k y.1 j + a.project τ s l y.2 j)
  · intro j hj h
    have hh := he.2 j hj h
    simp only [ink,a.isolate τ s,shear_add,h₁] at hh
    exact add_right_cancel hh

lemma separate (hl : l < k) (hf : a.Fits R L k (τ k)) (hg : a.Fits R L l (τ l))
    (hx : x ∈ a.deck R L τ k l) (hy : y ∈ a.deck R L τ k l)
    (he : Same R k l (a.ink τ k l x) (a.ink τ k l y))
    (hp : a.part τ k l x = a.part τ k l y) : x = y := by
  obtain ⟨hu,hv⟩ := a.rest_equal hl hf hg hx hy he
  obtain ⟨hx₁,hx₂⟩ := mem_product.mp hx
  obtain ⟨hy₁,hy₂⟩ := mem_product.mp hy
  let s := a.region k l
  have hp₁ : a.key s k x.1 = a.key s k y.1 := by
    simpa only [part,part_lead] using congrArg (fun z => a.lead z.1) hp
  have hp₂ : a.key s l x.2 = a.key s l y.2 := by
    simpa only [part,part_lead] using congrArg (fun z => a.lead z.2) hp
  have h₁ := a.core.injective k s (a.core.cut_in (mem_sdiff.mp hx₁).1 s)
    (a.core.cut_in (mem_sdiff.mp hy₁).1 s) hp₁
  have h₂ := a.core.injective l s (a.core.cut_in (mem_sdiff.mp hx₂).1 s)
    (a.core.cut_in (mem_sdiff.mp hy₂).1 s) hp₂
  apply Prod.ext
  · exact (a.core.cover s x.1).symm.trans ((congrArg₂ (·+·) h₁ hu).trans (a.core.cover s y.1))
  · exact (a.core.cover s x.2).symm.trans ((congrArg₂ (·+·) h₂ hv).trans (a.core.cover s y.2))

lemma mixed (hl : l ∈ Ico L k) (hf : a.Fits R L k (τ k)) (hg : a.Fits R L l (τ l))
    (hx : x ∈ a.deck R L τ k l) : (a.agreement R L τ k l x).card ≤ a.g := by
  have ht := (mem_Ico.mp hl).2
  by_cases ho : l < a.time k
  · apply le_trans (b := (a.candidates R k l (τ k) (a.part τ k l x)).card)
    · apply card_le_card_of_injOn (a.part τ k l)
      · intro y hy
        obtain ⟨hy,he⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨a.part_pool hf hg hy,
          a.subtract ht hf hg hx hy he⟩,a.works⟩
      · intro y hy z hz h
        obtain ⟨hy,h₁⟩ := mem_filter.mp hy
        obtain ⟨hz,h₂⟩ := mem_filter.mp hz
        exact a.separate ht hf hg hy hz (h₁.symm.trans h₂) h
    · by_contra! h
      obtain ⟨hu,hn⟩ := mem_sdiff.mp (mem_product.mp hx).1
      apply hn
      apply mem_biUnion.mpr
      refine ⟨l,hl,mem_filter.mpr ⟨hu,mem_image.mpr ⟨a.part τ k l x,?_,?_⟩⟩⟩
      · exact mem_filter.mpr ⟨a.part_pool hf hg hx,ho,h⟩
      · exact a.part_lead _ _ _ _
  · exact (a.complete ht (le_of_not_gt ho) hf hg hx).trans ((by decide : 1 ≤ 128).trans a.hg)

end Plan

end Erdos749.Relay
