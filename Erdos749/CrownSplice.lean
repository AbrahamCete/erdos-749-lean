import Erdos749.CrownSpark

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Crown

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


lemma stitched (h : Hook I Y) (g : Hook I Z) (hi : Disjoint I X) (hy : Disjoint Y Z)
    (hu : 3 ≤ (Y ∩ X).card) (hv : (Z ∩ X).Nonempty)
    (hr : I ∪ (Y ∪ Z) ⊆ range N) : joint a X N ((I ∪ (Y ∪ Z)) \ X) := by
  let A := (I ∪ Y) \ X
  let B := (I ∪ Z) \ (X ∪ A)
  have he : A ∈ gates X N := by
    refine gate_iff.mpr ⟨?_,h.residual X,?_⟩
    · exact sdiff_subset.trans ((union_subset_union (subset_refl I)
        (subset_union_left (s₂ := Z))).trans hr)
    have hh := card_le_card (inter_subset_inter (subset_union_right (s₁ := I) (s₂ := Y))
      (subset_refl X))
    have := h.eight;have := card_sdiff_add_card_inter (I ∪ Y) X
    unfold A; omega
  have hf : B ∈ gates (X ∪ A) N := by
    refine gate_iff.mpr ⟨?_,g.residual _,?_⟩
    · exact sdiff_subset.trans ((union_subset_union (subset_refl I)
        (subset_union_right (s₁ := Y))).trans hr)
    have hb : B ⊆ Z \ X := by
      intro i hm
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hm
      refine mem_sdiff.mpr ⟨(mem_union.mp h1).resolve_left (fun ht => h2 ?_),
        fun hx => h2 (mem_union_left _ hx)⟩
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_union_left _ ht,fun hx => h2 (mem_union_left _ hx)⟩)
    have := card_pos.mpr hv
    have := card_sdiff_add_card_inter Z X
    have := g.six
    exact (card_le_card hb).trans (by omega)
  have ht : A ⊆ (I ∪ (Y ∪ Z)) \ X :=
    sdiff_subset_sdiff (union_subset_union (subset_refl _) subset_union_left) (subset_refl _)
  have hw : ((I ∪ (Y ∪ Z)) \ X) \ A = B := by ext; simp [A,B]; tauto
  exact ⟨A,he,ht,by rw [hw]; exact ⟨hf,spark h g hi hy he hf⟩⟩

lemma touches_big (hx : 6 ≤ X.card) (hy : Y.card = 6) (hs : X ⊆ Y ∪ Z) (he : X ≠ Y) :
    (Z ∩ X).Nonempty := by
  by_contra hn
  apply he
  refine eq_of_subset_of_card_le ?_ (by omega)
  intro i hi
  exact (mem_union.mp (hs hi)).resolve_right fun h => hn ⟨i,mem_inter.mpr ⟨h,hi⟩⟩

lemma touches (hx : X.card = 6) (hy : Y.card = 6) (hs : X ⊆ Y ∪ Z) (he : X ≠ Y) :
    (Z ∩ X).Nonempty := touches_big hx.ge hy hs he

lemma splice_big (h : Hook I Y) (g : Hook I Z) (hy : Disjoint Y Z) (hc : Disjoint X T)
    (hs : X ∪ T = Y ∪ Z) (hx : 6 ≤ X.card) (he : X ≠ Y) (hf : X ≠ Z)
    (hr : X ∪ T ⊆ range N) : joint a X (2*N+1) (I ∪ T) ∧ Disjoint I T := by
  have h1 : X ⊆ Y ∪ Z := by rw [← hs]; exact subset_union_left
  have h2 : Disjoint I (X ∪ T) := by rw [hs]; exact disjoint_union_right.mpr ⟨h.dis,g.dis⟩
  obtain ⟨h3,h4⟩ := disjoint_union_right.mp h2
  have h5 : I ∪ (Y ∪ Z) ⊆ range (2*N+1) := by
    rw [← hs]
    rw [hs] at hr
    exact union_subset (h.within (subset_union_left.trans hr))
      ((by rwa [hs] : X ∪ T ⊆ range N).trans (range_mono (by omega)))
  have ht : (I ∪ (Y ∪ Z)) \ X = I ∪ T := by
    rw [← hs]
    ext i
    simp
    have hi : i ∈ I → i ∉ X := fun h => disjoint_left.mp h3 h
    have hj : i ∈ X → i ∉ T := fun h => disjoint_left.mp hc h
    tauto
  refine ⟨?_,h4⟩
  rw [← ht]
  by_cases hu : 3 ≤ (Y ∩ X).card
  · exact stitched h g h3 hy hu (touches_big hx h.six h1 he) h5
  have hh : X ⊆ (Y ∩ X) ∪ (Z ∩ X) := by
    intro i hi
    rcases mem_union.mp (h1 hi) with hi'|hi'
    · exact mem_union_left _ (mem_inter.mpr ⟨hi',hi⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨hi',hi⟩)
  have hv : 3 ≤ (Z ∩ X).card := by
    have := (card_le_card hh).trans (card_union_le _ _)
    omega
  rw [union_comm Y Z]
  exact stitched g h h3 hy.symm hv (touches_big hx g.six (by rwa [union_comm]) hf)
    (by rwa [union_comm Z Y])

lemma splice (h : Hook I Y) (g : Hook I Z) (hy : Disjoint Y Z) (hc : Disjoint X T)
    (hs : X ∪ T = Y ∪ Z) (hx : X.card = 6) (he : X ≠ Y) (hf : X ≠ Z)
    (hr : X ∪ T ⊆ range N) : joint a X (2*N+1) (I ∪ T) ∧ Disjoint I T :=
  splice_big h g hy hc hs hx.ge he hf hr

end Erdos749.Moment.Crown
