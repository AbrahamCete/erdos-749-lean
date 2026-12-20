import Erdos749.ExposureUniform

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Exposure

/-! The two parts of an r-subset, inside and outside a fixed F. -/

variable {S A F G X Y : Bits} {r j : ℕ}

def slice (S F : Bits) (r j : ℕ) :=
  (powersetCard r S).filter fun G => (F ∩ G).card = j

def ways (m l r j : ℕ) := C l j * C (m-l) (r-j)

lemma split_gen (F G : Bits) : (F ∩ G) ∪ (G \ F) = G := by
  ext i
  simp only [mem_union,mem_inter,Finset.mem_sdiff]
  tauto

lemma split_inter (hx : X ⊆ F) (hy : Y ⊆ S \ F) :
    F ∩ (X ∪ Y) = X := by
  ext i
  simp only [mem_inter,mem_union]
  exact ⟨fun h => h.2.resolve_right (fun hi => (mem_sdiff.mp (hy hi)).2 h.1),
    fun h => ⟨hx h,Or.inl h⟩⟩

lemma split_diff (hx : X ⊆ F) (hy : Y ⊆ S \ F) :
    (X ∪ Y) \ F = Y := by
  ext i
  rw [Finset.mem_sdiff,mem_union]
  exact ⟨fun h => h.1.resolve_left (fun hi => h.2 (hx hi)),
    fun h => ⟨Or.inr h,(mem_sdiff.mp (hy h)).2⟩⟩

lemma split_query (hx : X ⊆ F) (hy : Y ⊆ S \ F) (A : Bits) :
    query A (X ∪ Y) = query (F ∩ A) X * query (A \ F) Y := by
  have he : A ⊆ X ∪ Y ↔ F ∩ A ⊆ X ∧ A \ F ⊆ Y := by
    constructor
    · intro h
      constructor
      · rw [← split_inter hx hy]
        exact inter_subset_inter (subset_refl _) h
      · rw [← split_diff hx hy]
        exact sdiff_subset_sdiff_left _ h
    · intro h
      exact (split_gen F A).symm.le.trans (union_subset_union h.1 h.2)
  simp only [query,he]
  split_ifs <;> first | tauto | norm_num

lemma slice_sum (hf : F ⊆ S) (hj : j ≤ r) (f : Bits → ℝ) :
    ∑ G ∈ slice S F r j, f G =
      ∑ p ∈ powersetCard j F ×ˢ powersetCard (r-j) (S \ F), f (p.1 ∪ p.2) := by
  refine sum_bij' (fun G _ => (F ∩ G,G \ F)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro G hg
    obtain ⟨hg,he⟩ := mem_filter.mp hg
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hg
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_left,he⟩,
      mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left _ hs,by rw [card_sdiff,hc,he]⟩⟩
  · intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hx
    obtain ⟨h₃,h₄⟩ := mem_powersetCard.mp hy
    have hd := Disjoint.mono h₁ h₃ disjoint_sdiff
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨union_subset (h₁.trans hf) (h₃.trans sdiff_subset),
        by rw [card_union_of_disjoint hd,h₂,h₄]; omega⟩,by rw [split_inter h₁ h₃,h₂]⟩
  · exact fun _ _ => split_gen _ _
  · intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    have hl := (mem_powersetCard.mp hx).1
    have hr := (mem_powersetCard.mp hy).1
    rw [split_inter hl hr,split_diff hl hr]
  · exact fun _ _ => congrArg f (split_gen _ _).symm

lemma slice_card (hf : F ⊆ S) (hj : j ≤ r) :
    ((slice S F r j).card:ℝ) = ways S.card F.card r j := by
  simpa [ways,C,card_sdiff_of_subset hf] using slice_sum hf hj (fun _ => 1)

lemma slice_query (hf : F ⊆ S) (hj : j ≤ r) (ha : A ⊆ S) :
    (∑ G ∈ slice S F r j, query A G) = ways S.card F.card r j *
      (share F.card j (F ∩ A).card * share (S.card-F.card) (r-j) (A \ F).card) := by
  rw [slice_sum hf hj]
  calc
    _ = (∑ X ∈ powersetCard j F, query (F ∩ A) X) *
        ∑ Y ∈ powersetCard (r-j) (S \ F), query (A \ F) Y := by
      rw [Finset.sum_mul_sum,← sum_product']
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨hx,hy⟩ := mem_product.mp hp
      exact split_query (mem_powersetCard.mp hx).1 (mem_powersetCard.mp hy).1 _
    _ = _ := by
      rw [query_sum inter_subset_left,query_sum (sdiff_subset_sdiff_left F ha),
        card_sdiff_of_subset hf,ways]
      ring

end Erdos749.Moment.Exposure
