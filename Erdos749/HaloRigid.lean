import Erdos749.HaloChip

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

lemma Fixed.similar (h : Fixed n X Y e) (hs : Witness (X ∪ e) (Y ∪ e) S m)
    (ht : Witness (X ∪ e) (Y ∪ e) T t) (hi : i ∈ S ∩ T) (hx : i ∉ X ∪ e) : m = t := by
  by_contra hne
  obtain ⟨hs',ht'⟩ := mem_inter.mp hi
  have hi' := mem_sdiff.mpr ⟨(mem_union.mp (hs.inside hs')).resolve_left hx,hx⟩
  have he := (hs.sym _ hs').1
  have he' := (ht.sym _ ht').1
  have hn := h.known hs; have hm := h.known ht
  obtain ⟨hj,hj'⟩ := hs.new_pair hn h.cold hs' hx
  obtain ⟨hk,hk'⟩ := ht.new_pair hm h.cold ht' hx
  have hu := unspent h.cold hi' hj hj' (matched hn (by omega)) hk hk' (by omega)
  exact hu (mate (values_mono subset_union_left hm)
    (mem_union_right _ (mem_insert_self _ _)) (by omega))

structure Paired (n : ℕ) (X Y e : V) : Prop where
  go : Fixed n X Y e
  back : Fixed n Y X e

lemma Paired.swap (h : Paired n X Y e) : Paired n Y X e := ⟨h.back,h.go⟩

lemma Paired.unique (h : Paired n X Y e) (hs : Witness (X ∪ e) (Y ∪ e) S m)
    (ht : Witness (X ∪ e) (Y ∪ e) T t) : m = t := by
  by_contra hh
  have hu : S ∩ T ⊆ (X ∪ e) ∩ (Y ∪ e) := fun _ hi => mem_inter.mpr
    ⟨by_contra fun hx => hh (h.go.similar hs ht hi hx),
      by_contra fun hy => hh (h.back.similar hs.swap ht.swap hi hy)⟩
  have := card_le_card hu
  have := card_le_card (union_subset hs.inside ht.inside)
  have := card_union_add_card_inter S T
  have := card_union_add_card_inter (X ∪ e) (Y ∪ e)
  have := hs.big; have := ht.big; have := h.go.sized; have := h.back.sized; omega

lemma Paired.pairs (h : Paired n X Y e) (hs : Witness (X ∪ e) (Y ∪ e) S m) :
    Quint.Even m ((Y ∪ e) \ (X ∪ e)) := by
  have he (i) (hi : i ∈ (Y ∪ e) \ (X ∪ e)) :
      i ≤ m ∧ m-i ∈ (Y ∪ e) \ (X ∪ e) ∧ m-i ≠ i := by
    obtain ⟨T,t,ht,hh⟩ := h.go.linked _ hi
    have hne := h.unique hs hh
    subst t
    exact ⟨(hh.sym _ ht).1, hh.new_pair (h.go.known hh) h.go.cold ht (mem_sdiff.mp hi).2⟩
  exact ⟨fun i hi => ⟨(he i hi).1,(he i hi).2.1⟩,fun i hi => by
    have := he i hi; omega⟩

lemma Paired.major (h : Paired n X Y e) (hs : Witness (X ∪ e) (Y ∪ e) S m) :
    4 ≤ (spine m (X ∪ e)).card := by
  have hh := hs.cores
  rw [core_union (h.pairs hs)] at hh
  have hh := hh.trans (card_union_le _ _)
  have he := (h.pairs hs).size
  rw [diff] at he hh
  have := (card_le_card (sdiff_subset (s:=Y) (t:=X ∪ e))).trans h.go.right
  omega

structure Stable (n : ℕ) (X Y e : V) : Prop where
  go : Clear n X Y e
  back : Clear n Y X e

lemma Stable.swap (h : Stable n X Y e) : Stable n Y X e := ⟨h.back,h.go⟩

lemma Stable.both (h : Stable n X Y e) : Paired n X Y e := ⟨h.go.toFixed,h.back.toFixed⟩

lemma Stable.pairs (h : Stable n X Y e) (hs : Witness (X ∪ e) (Y ∪ e) S m) :
    Quint.Even m ((Y ∪ e) \ (X ∪ e)) := h.both.pairs hs

lemma Stable.major (h : Stable n X Y e) (hs : Witness (X ∪ e) (Y ∪ e) S m) :
    4 ≤ (spine m (X ∪ e)).card := h.both.major hs

/-- A chip outside the row cannot carry any part of an unrelated reflection. -/
lemma Stable.avoids (h : Stable n X Y e) (hs : Witness (X ∪ e) (Y ∪ e) S m)
    (hne : n ≠ m) (hx : ¬ e ⊆ X) :
    Disjoint e (spine m (X ∪ e ∪ (Y ∪ e))) := by
  rw [core_union (h.pairs hs)]
  apply disjoint_left.mpr
  intro i hi hu
  have hp := h.go.chip i hi
  have hv := (mem_union.mp hu).resolve_right
    (fun hh => (mem_sdiff.mp hh).2 (mem_union_right _ hi))
  exact clean_off h.go.fine hx hi (determine (present n X) hne hv (h.major hs)
    (show i+(n-i)=n by omega) (union_subset_union (into _ _) hp.2.le))

lemma Stable.included (h : Stable n X Y e) (hs : Witness (X ∪ e) (Y ∪ e) S m)
    (hne : n ≠ m) (hy : e ⊆ Y) : e ⊆ X := by
  by_contra hx
  obtain ⟨i,hi,-⟩ := not_subset.mp hx
  have he := h.go.chip i hi
  have h2 := (h.go.chip.pure h.go.fine hx).1.2 i hi
  have h3 : e.card = 2 := by rw [he.2,card_pair (by omega)]
  have hd : Disjoint e (spine m (Y ∪ e)) :=
    (h.avoids hs hne hx).mono_right (core_mono subset_union_right m)
  have hh := card_le_card (union_subset hy ((core_sub m (Y ∪ e)).trans
    (union_subset (subset_refl Y) hy)))
  rw [card_union_of_disjoint hd] at hh
  have := h.swap.major hs.swap
  have := h.go.right
  omega

lemma Stable.change (h : Stable n X Y e) (hs : Witness (X ∪ e) (Y ∪ e) S m)
    (hne : n ≠ m) : Y \ (X ∪ e) = Y \ X := by
  apply Subset.antisymm (sdiff_subset_sdiff (subset_refl _) subset_union_left)
  intro i hi
  obtain ⟨hy,hx⟩ := mem_sdiff.mp hi
  refine mem_sdiff.mpr ⟨hy,fun hh => ?_⟩
  have he := (mem_union.mp hh).resolve_left hx
  by_cases hu : e ⊆ Y
  · exact hx (h.included hs hne hu he)
  exact disjoint_left.mp (h.go.chip.pure h.back.fine hu).2 he hy

end Erdos749.Moment.Halo
