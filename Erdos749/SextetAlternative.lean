import Erdos749.SextetSpine

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Sextet

open Mosaic Quint Localize
variable {P X Y Z D A B U S T F J : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

/-- If all vertices other than the two ends of a varying n-pair are
known, an m-core involving either end determines that end. -/
lemma determine (hn : n ∈ values P) (hne : n ≠ m)
    (hi : i ∈ spine m Y) (hh : 4 ≤ (spine m Y).card)
    (he : i+j=n) (hg : Y ⊆ P ∪ {i,j}) : i ∈ book P := by
  have known (k) (hk : k ∈ Y) (h1 : k ≠ i) (h2 : k ≠ j) : k ∈ P :=
    (mem_union.mp (hg hk)).resolve_right (by simp [h1,h2])
  obtain ⟨_,u,hu,hne',he'⟩ := core_iff.mp hi
  have up := known u hu hne' (by omega)
  by_cases hj : j ∈ spine m Y
  · obtain ⟨_,v,hv,hv',hv''⟩ := core_iff.mp hj
    exact half_diff hn (known _ hv (by omega) hv') up (by omega)
  have he'' : ¬ spine m Y ⊆ {i,u} := by
    intro ht
    have := (card_le_card ht).trans (card_insert_le _ _)
    rw [card_singleton] at this
    omega
  obtain ⟨v,hv,hv'⟩ := not_subset.mp he''
  simp only [mem_insert,mem_singleton,not_or] at hv'
  have vp := known v (core_sub _ _ hv) hv'.1 (fun h => hj (h ▸ hv))
  obtain ⟨-,w,hw,hw',hw''⟩ := core_iff.mp hv
  have hw1 := (core_even m Y).1 _ hv
  have hw2 : w ∈ spine m Y := by rw [show w=m-v by omega];exact hw1.2
  exact mate (sum_known vp (known _ hw (by omega) (fun h => hj (h ▸ hw2))) hw'') up he'

lemma second (h : Quint.Even n D) (hc : D.card = 4) (hi : i ∈ D) :
    ∃ k ∈ D, ∃ j ∈ D, j ≠ k ∧ k+j=n ∧ i ≠ k ∧ i ≠ j ∧ D ⊆ {k,j} ∪ {i,n-i} := by
  have hh : ¬ D ⊆ {i,n-i} := by
    intro h
    have := (card_le_card h).trans (card_insert_le _ _)
    rw [card_singleton] at this;omega
  obtain ⟨k,hk,hk'⟩ := not_subset.mp hh
  simp only [mem_insert,mem_singleton,not_or] at hk'
  obtain ⟨h1,h2⟩ := h.1 i hi
  obtain ⟨h3,h4⟩ := h.1 k hk
  have := h.2 k hk; have := h.2 i hi
  refine ⟨k,hk,_,h4,by omega,by omega,by omega,by omega,?_⟩
  have hsub : {k,n-k} ∪ {i,n-i} ⊆ D :=
    union_subset (insert_subset hk (singleton_subset_iff.mpr h4))
      (insert_subset hi (singleton_subset_iff.mpr h2))
  apply (eq_of_subset_of_card_le hsub ?_).ge
  rw [card_union_of_disjoint (by simp; omega),
    card_insert_of_notMem (by simp;omega),card_insert_of_notMem (by simp;omega),
    card_singleton,card_singleton,hc]

lemma unique_core (hn : n ∈ values X) (hb : ¬ Burn X (Y \ X))
    (h : Quint.Even n (Y \ X)) (hc : (Y \ X).card = 4) (hy : Y.card ≤ 6)
    (hm : 4 ≤ (spine m Y).card) : n = m := by
  by_contra hne
  have hx : ¬ spine m Y ⊆ X := by
    intro hu
    have hh := card_le_card (subset_inter (core_sub _ _ : spine m Y ⊆ Y) hu)
    have := card_sdiff_add_card_inter Y X
    omega
  obtain ⟨i,hi,hi'⟩ := not_subset.mp hx
  have hu := mem_sdiff.mpr ⟨core_sub _ _ hi,hi'⟩
  have he := (h.1 _ hu).1
  obtain ⟨k,hk,j,hj,h1,h2,h3,h4,h5⟩ := second h hc hu
  apply unspent hb hk hj h1 (matched hn h2) hu h3 h4
  apply determine (values_mono subset_union_left hn) hne hi hm (show i + (n-i) = n by omega)
  intro x hx'
  by_cases hh : x ∈ X
  · exact mem_union_left _ (mem_union_left _ hh)
  rcases mem_union.mp (h5 (mem_sdiff.mpr ⟨hx', hh⟩)) with hf | hf
  · exact mem_union_left _ (mem_union_right _ hf)
  exact mem_union_right _ hf

end Erdos749.Moment.Sextet
