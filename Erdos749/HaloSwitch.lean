import Erdos749.HaloRigid

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Halo

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}
  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}
  {e f W G₀ X₀ Y₀ : V} {u v t : ℕ}

lemma Stable.other (h : Stable n X Y e) (hs : Witness (X ∪ e) (Y ∪ e) S m)
    (hne : n ≠ m) : ∃ T, Witness X Y T m := by
  refine ⟨_,⟨?_,(core_even m _).1,hs.cores⟩⟩
  intro i hi
  by_contra ht
  have he : i ∈ e := by
    have := core_sub _ _ hi
    simp only [mem_union] at ht this
    tauto
  exact disjoint_left.mp (h.avoids hs hne (fun hx => ht (mem_union_left _ (hx he)))) he hi

lemma Stable.chill (h : Stable n X Y e) (hs : Witness (X ∪ e) (Y ∪ e) S m)
    (hne : n ≠ m) : ¬ Burn (stem n X e) (Y \ X) := by
  rw [← h.change hs hne]; exact h.go.cool

lemma Stable.normal (h : Stable n X Y e) (hs : Witness (X ∪ e) (Y ∪ e) S m)
    (hne : n ≠ m) : Normal X Y :=
  ⟨h.go.left.trans (by decide),h.go.right.trans (by decide),
   no_burn (h.swap.chill hs.swap hne) (subset_union_left.trans (stem_in _ _ _)),
   no_burn (h.chill hs hne) (subset_union_left.trans (stem_in _ _ _))⟩

lemma Stable.true_pairs (h : Stable n X Y e) (hs : Witness (X ∪ e) (Y ∪ e) S m)
    (hne : n ≠ m) : Quint.Even m (Y \ X) := by
  rw [← h.change hs hne, ← diff]
  exact h.pairs hs

lemma Stable.large (h : Stable n X Y e) (hs : Witness (X ∪ e) (Y ∪ e) S m)
    (hne : n ≠ m) : 4 ≤ (Y \ X).card := by
  obtain ⟨T,ht⟩ := h.other hs hne
  have hh := ht.cores
  rw [core_union (h.true_pairs hs hne)] at hh
  have := hh.trans (card_union_le _ _)
  have := (core_even m X).size; have := (card_le_card (core_sub m X)).trans h.go.left
  omega

lemma Stable.fresh (h : Stable n X Y e) (hs : Witness (X ∪ e) (Y ∪ e) S m)
    (hne : n ≠ m) (hi : i ∈ spine n Y) : i ∈ X := by
  obtain ⟨hi,j,hj,h1,h2⟩ := core_iff.mp hi
  have hh := h.chill hs hne
  by_contra hx
  have hi' := mem_sdiff.mpr ⟨hi,hx⟩
  have hn := extended n X e
  have hj' : j ∉ X := fun hjx => bare hh hi'
    (mate hn (stem_in _ _ _ (mem_union_left _ hjx)) h2)
  have hu := h.true_pairs hs hne
  obtain ⟨he,hk⟩ := hu.1 _ hi'
  have := hu.2 _ hi'
  have hm := values_mono (stem_in n _ _) (h.go.known hs)
  exact unspent hh hi' hk (by omega) (matched hm (by omega)) (mem_sdiff.mpr ⟨hj,hj'⟩)
    h1 (by omega) (mate (values_mono subset_union_left hn)
      (mem_union_right _ (mem_insert_self _ _)) (by omega))

def takes (n : ℕ) (X : V) := X.card ≤ 3 ∨ (spine n X).Nonempty
def target (n : ℕ) (X : V) := if takes n X then n else which X
def route (n : ℕ) (X : V) := (target n X, extra (target n X) X)

lemma Stable.follows (h : Stable n X Y e) (hs : Witness (X ∪ e) (Y ∪ e) S m)
    (hne : n ≠ m) : target n Y = m := by
  have hh := h.large hs hne
  have hu := (card_le_card (sdiff_subset (s:=Y) (t:=X)))
  have ht : ¬ takes n Y := by
    rintro (hc|⟨i,hi⟩)
    · omega
    have hsub : spine n Y ⊆ Y ∩ X := subset_inter (core_sub _ _) (fun _ => h.fresh hs hne)
    have := (core_even n Y).size
    have := card_pos.mpr (show (spine n Y).Nonempty from ⟨i,hi⟩)
    have := card_le_card hsub
    have := card_sdiff_add_card_inter Y X
    have := h.go.right
    omega
  obtain ⟨T,ht'⟩ := h.other hs hne
  rw [target,ite_eq_right ht]
  exact (h.normal hs hne).picked ht' (h.swap.true_pairs hs.swap hne) (h.true_pairs hs hne)

theorem Stable.elsewhere (h : Stable n X Y e) (hs : Witness (X ∪ e) (Y ∪ e) S m)
    (hne : n ≠ m) : route n X = route n Y := by
  rw [route,route,h.follows hs hne,h.swap.follows hs.swap hne,
    common (h.swap.true_pairs hs.swap hne) (h.true_pairs hs hne)]

lemma Stable.whole (h : Stable n X Y e) (hp : Quint.Even n ((Y ∪ e) \ (X ∪ e))) :
    Quint.Even n (Y \ X) := by
  have he (i) (hi : i ∈ Y \ X) : i ≤ n ∧ n-i ∈ Y \ X ∧ 2*i ≠ n := by
    obtain ⟨hy,hx⟩ := mem_sdiff.mp hi
    by_cases hu : i ∈ e
    · have ha : e ⊆ Y := by_contra fun hh =>
        disjoint_left.mp (h.go.chip.pure h.back.fine hh).2 hu hy
      have hh := h.go.chip.even h.go.fine
      have hi' := mem_sdiff.mpr ⟨hu,hx⟩
      obtain ⟨he,hj⟩ := hh.1 i hi'
      exact ⟨he,sdiff_subset_sdiff ha (subset_refl _) hj,hh.2 _ hi'⟩
    rw [diff] at hp
    have hi' : i ∈ Y \ (X ∪ e) := mem_sdiff.mpr ⟨hy,by simp [hx,hu]⟩
    obtain ⟨he,hj⟩ := hp.1 i hi'
    exact ⟨he,sdiff_subset_sdiff (subset_refl _) subset_union_left hj,hp.2 _ hi'⟩
  exact ⟨fun i hi => ⟨(he i hi).1,(he i hi).2.1⟩,fun i hi => (he i hi).2.2⟩

lemma directed_to (hx : X.card ≤ 5) (hne : X ≠ Y) (hp : Quint.Even n (Y \ X))
    (hq : Quint.Even n (X \ Y)) : target n Y = n := by
  apply ite_eq_left
  by_cases hh : Y ⊆ X
  · have hnot : ¬ X ⊆ Y := fun h => hne (Subset.antisymm h hh)
    obtain ⟨i,hi,hi'⟩ := not_subset.mp hnot
    have := card_pos.mpr (show (X \ Y).Nonempty from ⟨i,mem_sdiff.mpr ⟨hi,hi'⟩⟩)
    have := hq.size; have := card_sdiff_of_subset hh; have := card_le_card hh
    exact Or.inl (by omega)
  obtain ⟨i,hi,hi'⟩ := not_subset.mp hh
  exact Or.inr ⟨i,to_core hp sdiff_subset (mem_sdiff.mpr ⟨hi,hi'⟩)⟩

theorem Stable.same (h : Stable n X Y e) : route n X = route n Y := by
  by_cases he : X = Y
  · rw [he]
  by_cases hw : ∃ S m, Witness (X ∪ e) (Y ∪ e) S m ∧ n ≠ m
  · obtain ⟨S,m,hs,hh⟩ := hw; exact h.elsewhere hs hh
  have pair (X Y : V) (hs : Stable n X Y e)
      (hn : ∀ S m, Witness (X ∪ e) (Y ∪ e) S m → n = m) : Quint.Even n (Y \ X) := by
    apply hs.whole
    rcases ((Y ∪ e) \ (X ∪ e)).eq_empty_or_nonempty with h|⟨i,hi⟩
    · rw [h];exact ⟨by simp [Quint.Sym],by simp⟩
    obtain ⟨S,m,_,ht⟩ := hs.go.linked i hi
    rw [hn S m ht]; exact hs.pairs ht
  have hp := pair X Y h (fun S m ht => by_contra fun hm => hw ⟨S,m,ht,hm⟩)
  have hq := pair Y X h.swap (fun S m ht => by_contra fun hm => hw ⟨S,m,ht.swap,hm⟩)
  rw [route,route,directed_to h.go.left he hp hq,directed_to h.go.right (Ne.symm he) hq hp,
    common hq hp]

end Erdos749.Moment.Halo
