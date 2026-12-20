import Erdos749.VelaNoise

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

lemma leftover (hx : extra n X = U) : U ⊆ X := hx ▸ extra_sub n X

lemma complement (hx : extra n X = U) (hy : extra n Y = U) (hi : i ∈ Y \ X) :
    ∃ j ∈ Y \ X, j ≠ i ∧ i+j=n := by
  obtain ⟨hi,hg⟩ := mem_sdiff.mp hi
  have hh : i ∈ spine n Y := by
    by_contra ht
    exact hg (leftover hx (hy ▸ mem_sdiff.mpr ⟨hi,ht⟩))
  obtain ⟨_,j,hj,hji,he⟩ := core_iff.mp hh
  refine ⟨j,mem_sdiff.mpr ⟨hj,fun hj' => ?_⟩,hji,he⟩
  have hw : j ∈ spine n X := by
    by_contra ht
    have hu : j ∈ U := hx ▸ mem_sdiff.mpr ⟨hj',ht⟩
    exact (mem_sdiff.mp (show j ∈ extra n Y by rwa [hy])).2 (core_in hj hi (Ne.symm hji) (by omega))
  obtain ⟨_,k,hk,_,hu⟩ := core_iff.mp hw
  exact hg (by rwa [show i=k by omega])

lemma complements (hx : extra n X = U) (hy : extra n Y = U) : Quint.Even n (Y \ X) := by
  constructor
  · intro i hi
    obtain ⟨j,hj,_,he⟩ := complement hx hy hi
    exact ⟨by omega,by rwa [show n-i=j by omega]⟩
  intro i hi
  obtain ⟨j,_,hh,he⟩ := complement hx hy hi
  omega

lemma left_union (hx : extra n X = U) (hy : extra n Y = U) :
    extra n (X ∪ Y) = U := by
  have hh := extra_delete (X := X ∪ Y) (complements hx hy)
    (sdiff_subset.trans subset_union_right)
  rw [← hh,show (X ∪ Y) \ (Y \ X) = X by ext; simp; tauto,hx]

lemma hit_union (hx : extra n X = U) (hy : extra n Y = U) :
    hits n (X ∪ Y) = hits n X ∪ hits n Y := by
  refine Subset.antisymm ?_ (union_subset (hits_grow subset_union_left _)
    (hits_grow subset_union_right _))
  intro i hi
  obtain ⟨hi,hu,hv⟩ := mem_filter.mp hi
  by_cases hh : i ∈ X
  · by_cases hg : n-i ∈ X
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,hh,hg⟩)
    obtain ⟨j,hj,_,he⟩ := complement hx hy
      (mem_sdiff.mpr ⟨(mem_union.mp hv).resolve_left hg,hg⟩)
    have := (slot _ _).mp hi
    exact ((mem_sdiff.mp hj).2 (by rwa [show j=i by omega])).elim
  have hg := (mem_union.mp hu).resolve_left hh
  obtain ⟨j,hj,_,he⟩ := complement hx hy (mem_sdiff.mpr ⟨hg,hh⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨hi,hg,by rw [show n-i=j by omega];exact (mem_sdiff.mp hj).1⟩)

lemma core_ends (n) (X) : spine n X = ends n (hits n X) := by
  ext i
  constructor
  · intro hi
    obtain ⟨hi,j,hj,hne,he⟩ := core_iff.mp hi
    by_cases h : i < j
    · exact mem_union_left _ (mem_filter.mpr ⟨(slot _ _).mpr (by omega),
        hi,by rwa [show n-i=j by omega]⟩)
    have hj' : j ∈ hits n X :=
      mem_filter.mpr ⟨(slot _ _).mpr (by omega),hj,by rwa [show n-j=i by omega]⟩
    exact mem_union_right _ (mem_image.mpr ⟨j,hj',by omega⟩)
  intro hi
  rcases mem_union.mp hi with hi|hi
  · obtain ⟨hi,hx,hj⟩ := mem_filter.mp hi
    have := (slot _ _).mp hi
    exact core_in hx hj (by omega) (by omega)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  obtain ⟨hj,hi,hx⟩ := mem_filter.mp hj
  have := (slot _ _).mp hj
  exact core_in hx hi (by omega) (by omega)

lemma spread (a : Coin) (hx : extra n X = U) :
    wt a X = wt a U * ∏ i ∈ hits n X, a.prob n i := by
  rw [← hx,extra,core_ends]
  have hh : hits n X ⊆ slots n := filter_subset _ _
  unfold wt Coin.prob
  rw [← ends_prod hh a.p,prod_sdiff (ends_hits _ _)]

lemma two_slots (hx : X ∈ short N) (n) : (hits n X).card ≤ 2 := by
  have hh := no_more X n
  have := (short_iff.mp hx).2
  rw [Mosaic.r,ordered,count] at hh
  omega

end Erdos749.Moment.Vela
