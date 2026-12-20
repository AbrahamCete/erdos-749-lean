import Erdos749.VelaHit

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Vela

open Mosaic Quint Localize Sextet Zenith Halo
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}
  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c d q : M} {τ : ℝ}
  {e f W G₀ X₀ Y₀ : V} {u v t : ℕ} {ψ : M →ₗ[ℝ] ℝ}

  {μ β : ℝ}
  {w : Draw}

lemma peel (h : Quint.Even m D) (hne : D.Nonempty) :
    ∃ i ∈ slots m, duo m i ⊆ D := by
  obtain ⟨i,hi⟩ := hne
  obtain ⟨hle,hj⟩ := h.1 i hi
  have hn := h.2 i hi
  by_cases hh : i < m-i
  · exact ⟨i,(slot _ _).mpr hh,insert_subset hi (singleton_subset_iff.mpr hj)⟩
  have he : m-(m-i) = i := by omega
  exact ⟨m-i,(slot _ _).mpr (by omega),insert_subset hj (singleton_subset_iff.mpr (he.symm ▸ hi))⟩

lemma duo_two (hi : i ∈ slots m) : (duo m i).card = 2 := card_pair ((slot _ _).mp hi).ne

lemma duo_even (hi : i ∈ slots m) : Quint.Even m (duo m i) := by
  have := (slot _ _).mp hi
  constructor
  · intro j hj
    simp only [duo,mem_insert,mem_singleton] at hj ⊢
    omega
  intro j hj
  simp only [duo,mem_insert,mem_singleton] at hj
  omega

lemma clean (hX : X ⊆ P) (h0 : 0 ∈ P) (hi : i ∈ slots m)
    (hu : ∀ j ∈ duo m i, j ∉ book P) :
    i ∉ banned (values P) X m := by
  have hh (j) (hj : j ∈ duo m i) : j ∉ avoid (values P) X := by
    intro he
    apply hu _ hj
    apply mem_union_left
    rcases mem_union.mp he with hg|hg
    · rcases mem_union.mp hg with ht|ht
      · exact mem_union_left _ (mem_union_left _ (hX ht))
      obtain ⟨p,hp,q,hq,rfl⟩ := mem_image₂.mp ht
      exact mem_union_left _ (mem_union_right _ (mem_image₂.mpr ⟨p,hp,q,hX hq,rfl⟩))
    exact mem_union_right _ hg
  intro hg
  rcases mem_union.mp hg with ht|ht
  · exact hh _ (mem_insert_self _ _) ht
  obtain ⟨j,hj,hje⟩ := mem_image.mp ht
  have h1 : i ≠ 0 := by
    rintro rfl; exact hu _ (mem_insert_self _ _) (listed h0)
  have := (slot _ _).mp hi
  exact hh _ (mem_insert_of_mem (mem_singleton.mpr (show j=m-i by omega))) hj

lemma untouched (hX : X ⊆ P) (h0 : 0 ∈ P) (hi : i ∈ slots m)
    (hu : ∀ j ∈ duo m i, j ∉ book P) (ht : t ≠ m) :
    (t ∈ values P → r (extend m i X) t = r X t) ∧
      (r (extend m i X) t ≤ 4 ∨ r (extend m i X) t = r X t) := by
  have he := fun h => fresh_preserve hi (clean hX h0 hi hu) h ht
  refine ⟨he,?_⟩
  by_cases hh : t ∈ values P
  · exact Or.inr (he hh)
  exact Or.inl (fresh_new (fun h => hh (values_mono hX h)) _ _)

lemma residue (h : Quint.Even m D) (hi : i ∈ slots m) :
    Quint.Even m (D \ duo m i) :=
  ⟨h.1.sdiff (duo_even hi).1,fun _ hj => h.2 _ (mem_sdiff.mp hj).1⟩

lemma two_step (hX : X ⊆ P) (h0 : 0 ∈ P) (hm : m ∈ values P) (h : Quint.Even m D)
    (hc : D.card ≤ 5) (hb : ¬ Burn P D) (ht : t ≠ m) :
    (t ∈ values P → r (X ∪ D) t = r X t) ∧
      (r (X ∪ D) t ≤ 4 ∨ r (X ∪ D) t = r X t) := by
  rcases D.eq_empty_or_nonempty with hd|hd
  · simp [hd]
  obtain ⟨i,hi,hu⟩ := peel h hd
  have ha := untouched hX h0 hi (fun _ hj => bare hb (hu hj)) ht
  have h1 : (D \ duo m i).card ≤ 2 := by
    rw [card_sdiff_of_subset hu,duo_two hi]
    have := h.size
    omega
  rcases (D \ duo m i).eq_empty_or_nonempty with he|he
  · rw [Subset.antisymm (sdiff_eq_empty_iff_subset.mp he) hu]
    exact ha
  obtain ⟨j,hj,hv⟩ := peel (residue h hi) he
  have hv' : duo m j = D \ duo m i :=
    eq_of_subset_of_card_le hv (by rw [duo_two hj];exact h1)
  have h2 : ∀ k ∈ duo m j, k ∉ book (P ∪ duo m i) := by
    intro k hk
    obtain ⟨hh,hg⟩ := mem_sdiff.mp (hv hk)
    have := (slot _ _).mp hi
    simp only [duo,mem_insert,mem_singleton] at hg
    exact unspent hb (hu (mem_insert_self _ _))
      (hu (mem_insert_of_mem (mem_singleton_self _))) (by omega) (matched hm (by omega)) hh
      (by omega) (by omega)
  have h3 := untouched (X := extend m i X) (union_subset_union hX (subset_refl _))
    (mem_union_left _ h0) hj h2 ht
  rw [show X ∪ D = extend m j (extend m i X) by
    rw [extend,extend,hv',union_assoc,union_sdiff_of_subset hu]]
  exact ⟨fun h => (h3.1 (values_mono subset_union_left h)).trans (ha.1 h),
    h3.2.elim Or.inl fun he => he.symm ▸ ha.2⟩

end Erdos749.Moment.Vela
