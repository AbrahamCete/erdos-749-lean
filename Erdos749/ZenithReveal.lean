import Erdos749.ZenithReflection

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Zenith

open Mosaic Quint Localize Sextet
variable {P X Y Z D A B U S T F J : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


def Draw (C : Finset V) (D : V) := ∃ X ∈ C, X ⊆ D

lemma first_draw (h : Sweep a P D N) (hd : D.Nonempty) : Draw (deck a P N) D := by
  obtain ⟨i,hi⟩ := hd
  rcases sweep_first h i hi with hh | ⟨j,hj,hje,he⟩ | ⟨X,hx,he⟩
  · exact ⟨_,mem_union_left _ (mem_union_left _ (holds_single hh)),singleton_subset_iff.mpr hi⟩
  · exact ⟨_,mem_union_right _ (holds_pair hje he),insert_subset hi (singleton_subset_iff.mpr hj)⟩
  exact ⟨_,mem_union_left _ (mem_union_right _ hx),he⟩

lemma draw_single (h : Singled P D) : Draw (forcedSet P) D := by
  obtain ⟨i,hi,hh⟩ := h
  exact ⟨_,holds_single hh,singleton_subset_iff.mpr hi⟩

lemma twice_draw (h : Twice P D) :
    ∃ X ∈ forcedSet P, X ⊆ D ∧ Singled (P ∪ X) (D \ X) := by
  obtain ⟨i,hi,j,hj,hne,hb,hb'⟩ := h
  exact ⟨_,holds_single hb,singleton_subset_iff.mpr hi,j,mem_sdiff.mpr ⟨hj,by simp [hne]⟩,
    book_mono subset_union_left hb'⟩

/-- An arbitrary reversible pair in a Burn need not be at a known sum.
Replace its first vertex by its known pairing, if available. Its original
second vertex (or the next forced one) is now a singleton. -/
lemma cheap_draw (h : Sweep a P D N) (hb : Burn P D) :
    Draw (light a P N) D ∨ ∃ X ∈ knownPairs P, X ⊆ D ∧ Singled (P ∪ X) (D \ X) := by
  rcases hb with hh | ⟨i,hi,j,hj,hji,hij,k,hk,hki,hkj,hk'⟩
  · obtain ⟨X,hx,he⟩ := draw_single hh
    exact Or.inl ⟨_,mem_union_left _ hx,he⟩
  rcases sweep_first h i hi with hh | ⟨l,hl,hli,he⟩ | ⟨X,hx,he⟩
  · exact Or.inl ⟨_,mem_union_left _ (holds_single hh),singleton_subset_iff.mpr hi⟩
  · refine Or.inr ⟨_,holds_pair hli he,insert_subset hi (singleton_subset_iff.mpr hl),?_⟩
    by_cases hjl : j = l
    · subst l
      exact ⟨k,mem_sdiff.mpr ⟨hk,by simp [hki,hkj]⟩,hk'⟩
    exact ⟨j,mem_sdiff.mpr ⟨hj,by simp [hji,hjl]⟩,
      book_mono (insert_subset (mem_union_right _ (mem_insert_self _ _)) subset_union_left) hij.1⟩
  exact Or.inl ⟨_,mem_union_right _ hx,he⟩

/-- All visible rows, even exceptional ones, need at most one expensive
reversible pair. Any nonempty removal leaves at most five points. -/
def wide (P : V) (N : ℕ) := forcedSet P ∪ (choices P N).image pair

lemma wide_draw (h : Visible P D) (hh : D.card ≤ 6) (he : D ⊆ range N)
    (hd : D.Nonempty) : Draw (wide P N) D := by
  obtain ⟨i,hi,hb|⟨j,hj,hne,hu⟩⟩ := (h.reach hh).first hd
  · exact ⟨_,mem_union_left _ (holds_single hb),singleton_subset_iff.mpr hi⟩
  have hc : (⟨i,j⟩ : Σ _ : ℕ, ℕ) ∈ choices P N :=
    mem_sigma.mpr ⟨he hi,mem_filter.mpr ⟨he hj,hne,hu⟩⟩
  exact ⟨_,mem_union_right _ (mem_image_of_mem pair hc),insert_subset hi (singleton_subset_iff.mpr hj)⟩

lemma wide_size (hx : X ∈ wide P N) : X.Nonempty ∧ X.card ≤ 3 := by
  rcases mem_union.mp hx with hh|hh
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hh
    simp
  obtain ⟨z,_,rfl⟩ := mem_image.mp hh
  exact ⟨insert_nonempty _ _,card_le_two.trans (by decide)⟩

end Erdos749.Moment.Zenith
