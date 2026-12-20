import Erdos749.CrownTwin

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Crown

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


def exits (a : Coin) (P : V) (N : ℕ) := deck a P N ∪ (trail P).image (fun i => ({i}:V))

lemma exits_size (hx : X ∈ exits a P N) : X.Nonempty ∧ X.card ≤ 3 := by
  rcases mem_union.mp hx with hh|hh
  · exact deck_size hh
  obtain ⟨i,_,rfl⟩ := mem_image.mp hh
  simp

lemma moves (hs : Witness P D X n) (hp : P.card ≤ 6) (hd : D ⊆ range N)
    (hu : n ∈ values P ∨ 2 < (X ∩ P).card) : Draw (deck a P N) D := by
  by_cases hn : n ∈ values P
  · have hh : (X \ P).Nonempty := card_pos.mp (by
      have := hs.big
      have := card_sdiff_add_card_inter X P
      have := card_le_card (inter_subset_right (s₁ := X) (s₂ := P))
      omega)
    obtain ⟨i,hi⟩ := hh
    have hg := mem_sdiff.mp hi
    have he := (mem_union.mp (hs.inside hg.1)).resolve_left hg.2
    have h1 (hm : i ∈ book P) : Draw (deck a P N) D :=
      ⟨_,mem_union_left _ (mem_union_left _ (holds_single hm)),singleton_subset_iff.mpr he⟩
    obtain ⟨hl,hh⟩ := hs.sym _ hg.1
    rcases mem_union.mp (hs.inside hh) with hq | hq
    · exact h1 (mate hn hq (by omega))
    by_cases hz : n-i = i
    · exact h1 (centre hn (by omega))
    exact ⟨_,mem_union_right _ (holds_pair hz (by rwa [Nat.add_sub_of_le hl])),
      insert_subset he (singleton_subset_iff.mpr hq)⟩
  obtain ⟨Z,hz,he⟩ := reveal a hs hn hd (hu.resolve_left hn)
  exact ⟨_,mem_union_left _ (mem_union_right _ hz),he⟩

lemma no_exit (hs : Witness P Y X n) (hp : P.card ≤ 6) (hy : Y ∈ six N)
    (h : ¬ Draw (exits a P N) (Y \ P)) :
    Hook (X ∩ P) Y := by
  have hh : Witness P (Y \ P) X n := ⟨by simpa using hs.inside,hs.sym,hs.big⟩
  have hu : ¬ (n ∈ values P ∨ 2 < (X ∩ P).card) := by
    intro ht
    obtain ⟨Z,hz,he⟩ := moves (a := a) hh hp (sdiff_subset.trans (small_iff.mp hy).1) ht
    exact h ⟨_,mem_union_left _ hz,he⟩
  have he : X \ P ⊆ Y := fun _ hi =>
    (mem_union.mp (hs.inside (mem_sdiff.mp hi).1)).resolve_left (mem_sdiff.mp hi).2
  have ht := card_sdiff_add_card_inter X P
  have hv := card_le_card he
  have hw := (small_iff.mp hy).2
  have hx := hs.big
  have h1 : X \ P = Y := eq_of_subset_of_card_le he (by omega)
  have h2 : (X ∩ P) ∪ Y = X := by
    rw [← h1]; ext i; simp; tauto
  exact ⟨by omega,by omega,disjoint_left.mpr fun i hi hu =>
    (mem_sdiff.mp (show i ∈ X \ P by rwa [h1])).2 (mem_inter.mp hi).2,
    n,by rw [h2];exact hs.sym,fun he => hu (Or.inl (values_mono inter_subset_right he))⟩

/-- Only one transition can cost an unrestricted sum of squares. Its
entire old row consists exactly of two anchors. -/
theorem escape (hp : P.card ≤ 6) (hy : Y ∈ six N) (he : Linked P Y) (hg : Linked Y P)
    (hd : (Y \ P).Nonempty) (hx : ¬ Hook P Y) : Draw (exits a P N) (Y \ P) := by
  by_contra hh
  obtain ⟨i,hi⟩ := hd
  obtain ⟨X,n,_,hs⟩ := he _ hi
  have h := no_exit hs hp hy hh
  have hd' : Y \ P = Y := eq_of_subset_of_card_le sdiff_subset (by
    have hu := card_sdiff_add_card_inter X P
    have := h.two; have := h.six;have := hs.big
    have hq : X \ P ⊆ Y \ P := fun _ hj =>
      mem_sdiff.mpr ⟨(mem_union.mp (hs.inside (mem_sdiff.mp hj).1)).resolve_left
        (mem_sdiff.mp hj).2,(mem_sdiff.mp hj).2⟩
    have := card_le_card hq; omega)
  have ht : P ⊆ X ∩ P := by
    intro j hj
    by_contra hu
    have hv : j ∉ Y := fun hj' => (mem_sdiff.mp (show j ∈ Y \ P by rwa [hd'])).2 hj
    obtain ⟨Z,m,hz,hr⟩ := hg _ (mem_sdiff.mpr ⟨hj,hv⟩)
    have h2 := no_exit hr.swap hp hy hh
    have hn : X ∩ P ≠ Z ∩ P := fun e => hu (by rw [e];exact mem_inter.mpr ⟨hz,hj⟩)
    obtain ⟨k,hk,hz'⟩ := twin inter_subset_right inter_subset_right h h2 hn
    rw [hd'] at hh
    exact hh ⟨_,mem_union_right _ (mem_image_of_mem _ hz'),singleton_subset_iff.mpr hk⟩
  exact hx (by rwa [← show X ∩ P = P from Subset.antisymm inter_subset_right ht])

end Erdos749.Moment.Crown
