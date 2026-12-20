import Erdos749.PulsePrune

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Pulse

namespace Plan
variable (a : Plan) {p k l J : ℕ} {R : Row p} {x y : Link}

lemma mixed {X Y : Finset Word} (hJ : a.start ≤ J) (hl : l ∈ Ico J k)
    (hX : a.Chosen R J k X) (hY : a.Chosen R J l Y)
    (hx : x ∈ X ×ˢ Y) : (fibre R k l (X ×ˢ Y) x).card ≤ a.g := by
  have ht := (mem_Ico.mp hl).2
  obtain ⟨σ,j,hs⟩ := hX.paint
  have hw : X ×ˢ Y ⊆ a.kit.whole k l := product_subset_product hX.sub hY.sub
  let z := a.kit.replace k l x
  have hz : z ∈ a.kit.pool k l := a.kit.in_pool (hw hx)
  by_cases hu : z ∈ repeaters R k l (a.kit.pool k l)
  · have hb : (a.tally R k l j σ z).card ≤ a.g := by
      by_contra! h
      have hh := hs _ (mem_product.mp hx).1
      have hj : j ∈ a.shades k := hh.1 ▸ a.in_shades σ x.1
      have hr : σ ∈ a.riskAt R k l z :=
        mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,h⟩⟩
      exact hh.2 (mem_biUnion.mpr ⟨l,hl,mem_image.mpr ⟨z,mem_filter.mpr ⟨hu,hr⟩,rfl⟩⟩)
    apply le_trans _ hb
    apply card_le_card_of_injOn (a.kit.replace k l)
    · intro y hy
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨a.kit.in_pool (hw hy),
        a.kit.replace_same (hJ.trans (mem_Ico.mp hl).1) ht (hw hx) (hw hy) he⟩,(hs _ (mem_product.mp hy).1).1⟩
    · intro y hy v hv he
      obtain ⟨hy,hy'⟩ := mem_filter.mp hy
      obtain ⟨hv,hv'⟩ := mem_filter.mp hv
      exact a.kit.vertical (hw hy) (hw hv) (hy'.symm.trans hv') (by have h := congrArg Prod.fst he; exact h)
  · have hs' : fibre R k l (X ×ˢ Y) x ⊆ {x} := by
      intro y hy
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      have hh : z = a.kit.replace k l y := by
        by_contra hn
        exact hu (mem_filter.mpr ⟨hz,_,a.kit.in_pool (hw hy),
          a.kit.replace_same (hJ.trans (mem_Ico.mp hl).1) ht (hw hx) (hw hy) he,hn⟩)
      exact mem_singleton.mpr (a.kit.vertical (hw hx) (hw hy) he (by have h := congrArg Prod.fst hh; exact h)).symm
    exact (card_le_card hs').trans (by rw [card_singleton]; exact a.many)

end Plan

end Erdos749.Pulse
