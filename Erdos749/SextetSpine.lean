import Erdos749.SextetNormal

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Sextet

open Mosaic Quint Localize
variable {P X Y Z D A B U S T F J : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

/-- All complete strict pairs and the leftover vertices at n. -/
def spine (n : ℕ) (X : V) := X.filter fun i => ∃ j ∈ X, j ≠ i ∧ i+j=n
def extra (n : ℕ) (X : V) := X \ spine n X

lemma core_iff : i ∈ spine n X ↔ i ∈ X ∧ ∃ j ∈ X, j ≠ i ∧ i+j=n := mem_filter
lemma core_sub (n) (X) : spine n X ⊆ X := filter_subset _ _
lemma extra_sub (n) (X) : extra n X ⊆ X := sdiff_subset

lemma core_in (hi : i ∈ X) (hj : j ∈ X) (hne : j ≠ i) (he : i+j=n) : i ∈ spine n X :=
  core_iff.mpr ⟨hi,j,hj,hne,he⟩

lemma core_even (n) (X) : Quint.Even n (spine n X) := by
  constructor
  · intro i hi
    obtain ⟨hi,j,hj,hne,he⟩ := core_iff.mp hi
    exact ⟨by omega,by rw [show n-i=j by omega];exact core_in hj hi (Ne.symm hne) (by omega)⟩
  · intro i hi
    obtain ⟨_,j,_,hne,he⟩ := core_iff.mp hi
    omega

lemma to_core (h : Quint.Even n A) (ha : A ⊆ X) : A ⊆ spine n X := by
  intro i hi
  obtain ⟨he,hj⟩ := h.1 i hi
  have := h.2 i hi
  exact core_in (ha hi) (ha hj) (by omega) (by omega)

lemma core_mono (h : X ⊆ Y) (n) : spine n X ⊆ spine n Y :=
  to_core (core_even _ _) ((core_sub _ _).trans h)

lemma is_pure : extra n X = ∅ ↔ Quint.Even n X := by
  rw [extra,sdiff_eq_empty_iff_subset]
  exact ⟨fun h => by rw [Subset.antisymm h (core_sub _ _)];exact core_even _ _,
    fun h => to_core h (subset_refl _)⟩

lemma stale (hi : i ∈ extra n X) (hj : j ∈ X) (he : i+j=n) : j = i :=
  by_contra fun hn => (mem_sdiff.mp hi).2 (core_in (mem_sdiff.mp hi).1 hj hn he)

lemma core_delete (h : Quint.Even n D) :
    spine n (X \ D) = spine n X \ D := by
  have he : Quint.Even n (spine n X \ D) :=
    ⟨(core_even n X).1.sdiff h.1,fun i hi => (core_even n X).2 _ (mem_sdiff.mp hi).1⟩
  apply Subset.antisymm
  · exact fun _ hi => mem_sdiff.mpr ⟨core_mono sdiff_subset _ hi,
      (mem_sdiff.mp (core_sub _ _ hi)).2⟩
  exact to_core he (sdiff_subset_sdiff (core_sub _ _) (subset_refl _))

lemma extra_delete (h : Quint.Even n D) (hd : D ⊆ X) :
    extra n (X \ D) = extra n X := by
  rw [extra,core_delete h,extra]
  apply Finset.ext; intro i
  simp only [Finset.mem_sdiff]
  have hh : i ∈ D → i ∈ spine n X := fun hi => to_core h hd hi
  tauto

lemma core_union (h : Quint.Even n (Y \ X)) :
    spine n (X ∪ Y) = spine n X ∪ (Y \ X) := by
  have he : (X ∪ Y) \ (Y \ X) = X := by ext i; simp;tauto
  have hh := core_delete (X := X ∪ Y) h
  rw [he] at hh
  have hd := to_core (X := X ∪ Y) h (sdiff_subset.trans subset_union_right)
  rw [hh,sdiff_union_of_subset hd]

lemma common (h : Quint.Even n (X \ Y)) (h' : Quint.Even n (Y \ X)) :
    extra n X = extra n Y := by
  rw [← extra_delete (X := X) h sdiff_subset, ← extra_delete (X := Y) h' sdiff_subset,
    show X \ (X \ Y) = Y \ (Y \ X) by ext; simp; tauto]

lemma Witness.cores (hs : Witness X Y S n) : 8 ≤ (spine n (X ∪ Y)).card := by
  have hh : S ⊆ insert (n/2) (spine n (X ∪ Y)) := by
    intro i hi
    obtain ⟨he,hj⟩ := hs.sym _ hi
    by_cases hn : n-i=i
    · exact mem_insert.mpr (Or.inl (by omega))
    · exact mem_insert_of_mem (core_in (hs.inside hi) (hs.inside hj) hn (by omega))
  have := (card_le_card hh).trans (card_insert_le _ _)
  have := hs.big; have := (core_even n (X ∪ Y)).size; omega

lemma common_full (hs : Witness X Y S n) (hx : X.card ≤ 6) (hy : Y.card ≤ 6)
    (h : Quint.Even n (X \ Y)) (h' : Quint.Even n (Y \ X)) (hu : extra n X ≠ ∅) :
    (Y \ X).card = 4 ∧ spine n Y = Y \ X ∧ (X ∩ Y).card ≤ 2 := by
  have hl := common h h'
  have he := hs.cores
  rw [core_union h'] at he
  have := he.trans (card_union_le _ _)
  have := (core_even n X).size; have := (core_even n Y).size
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hu)
  have hp' := hp
  rw [hl] at hp'
  rw [extra,card_sdiff_of_subset (core_sub _ _)] at hp hp'
  have hh := to_core h' (X := Y) sdiff_subset
  have := card_le_card hh
  have := card_sdiff_add_card_inter Y X
  rw [inter_comm Y X] at this
  exact ⟨by omega,(eq_of_subset_of_card_le hh (by omega)).symm,by omega⟩

end Erdos749.Moment.Sextet
