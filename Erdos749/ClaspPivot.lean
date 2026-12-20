import Erdos749.HaloSwitch

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Clasp

open Mosaic Quint Localize Sextet Zenith Halo
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}
  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c d q : M} {τ : ℝ}
  {e f W G₀ X₀ Y₀ : V} {u v t : ℕ} {ψ : M →ₗ[ℝ] ℝ}

/-- With both anchor bits held fixed, even an exceptional chip has a
canonical reflection label: take a largest core on the enlarged row. -/
lemma maximize (N : ℕ) (X : V) :
    ∃ n ∈ range (2*N+1), ∀ m ∈ range (2*N+1), (spine m X).card ≤ (spine n X).card :=
  exists_max_image _ (fun n => (spine n X).card) (by exact ⟨0,mem_range.mpr (by omega)⟩)

def pivot (N : ℕ) (X : V) := (maximize N X).choose

lemma pivot_lt (N) (X) : pivot N X < 2*N+1 := mem_range.mp (maximize N X).choose_spec.1

lemma no_rival (hm : m ∈ values X) (hb : ¬ Burn X (Y \ X))
    (h : Quint.Even m (Y \ X)) (hc : (Y \ X).card ≤ 4)
    (hj : i ∈ Y \ X) (hi : i ∈ spine n Y) (hh : 4 ≤ (spine n Y).card) :
    m = n := by
  by_contra hne
  have he := (h.1 _ hj).1
  by_cases hu : Y ⊆ X ∪ {i,m-i}
  · exact bare hb hj (determine hm hne hi hh (by omega) hu)
  obtain ⟨k,hk,hk'⟩ := not_subset.mp hu
  simp only [mem_union,mem_insert,mem_singleton,not_or] at hk'
  have hk0 := mem_sdiff.mpr ⟨hk,hk'.1⟩
  have hd : (Y \ X).card = 4 := by
    have hu : ({i,m-i,k}:V) ⊆ Y \ X := insert_subset hj
      (insert_subset (h.1 _ hj).2 (singleton_subset_iff.mpr hk0))
    have ha := card_le_card hu
    have := h.2 _ hj
    rw [card_insert_of_notMem (by simp;omega),card_pair (by omega)] at ha
    have := h.size;omega
  obtain ⟨t,ht,j,hj',h1,h2,h3,h4,h5⟩ := second h hd hj
  apply unspent hb ht hj' h1 (matched hm h2) hj h3 h4
  apply determine (values_mono subset_union_left hm) hne hi hh (show i + (m-i) = m by omega)
  intro x hx'
  by_cases hb : x ∈ X
  · exact mem_union_left _ (mem_union_left _ hb)
  rcases mem_union.mp (h5 (mem_sdiff.mpr ⟨hx',hb⟩)) with hf|hf
  · exact mem_union_left _ (mem_union_right _ hf)
  exact mem_union_right _ hf

lemma chosen (h : Paired n X Y e) (hw : Witness (X ∪ e) (Y ∪ e) S m)
    (hy : Y ∪ e ⊆ range N) : pivot N (Y ∪ e) = m := by
  have h1 := h.swap.major hw.swap
  have h2 := h.back.known hw.swap
  obtain ⟨i,hi,j,hj,he⟩ := mem_image₂.mp h2
  have hm : m ∈ range (2*N+1) := mem_range.mpr (by
    have := mem_range.mp (hy hi);have := mem_range.mp (hy hj);omega)
  have h3 := (maximize N (Y ∪ e)).choose_spec.2 m hm
  let t := pivot N (Y ∪ e)
  change _ ≤ (spine t _).card at h3
  have hp := hw.swap.cores
  rw [core_union (h.swap.pairs hw.swap)] at hp
  have hp := hp.trans (card_union_le _ _)
  have hn : ¬ spine t (Y ∪ e) ⊆ X ∪ e := by
    intro hu
    have := card_le_card (subset_inter (core_sub _ _) hu)
    have hh := card_sdiff_add_card_inter (X ∪ e) (Y ∪ e)
    rw [inter_comm] at hh
    have := h.go.sized
    omega
  obtain ⟨k,hk,hk'⟩ := not_subset.mp hn
  have hc : ((Y ∪ e) \ (X ∪ e)).card ≤ 4 := by
    have hh := (h.pairs hw).size
    rw [Halo.diff] at hh ⊢
    have := (card_le_card (sdiff_subset (s:=Y) (t:=X ∪ e))).trans h.go.right
    omega
  exact (no_rival (h.go.known hw) h.go.cold (h.pairs hw) hc
    (mem_sdiff.mpr ⟨core_sub _ _ hk,hk'⟩) hk (h1.trans h3)).symm

def tag (N : ℕ) (e X : V) := (pivot N (X ∪ e), extra (pivot N (X ∪ e)) X)

lemma cut (h : Disjoint Y e) : (Y ∪ e) \ (X ∪ e) = Y \ X := by
  rw [Halo.diff]
  ext i
  simp only [Finset.mem_sdiff,mem_union]
  have hi : i ∈ Y → i ∉ e := fun hi => disjoint_left.mp h hi
  tauto

lemma same (h : Paired n X Y e) (hx : X ∪ e ⊆ range N) (hy : Y ∪ e ⊆ range N)
    (dx : Disjoint X e) (dy : Disjoint Y e) : tag N e X = tag N e Y := by
  by_cases hh : X = Y
  · rw [hh]
  have hw : ∃ S m, Witness (X ∪ e) (Y ∪ e) S m := by
    by_cases hz : Y ⊆ X
    · obtain ⟨i,hi,hi'⟩ := not_subset.mp (show ¬ X ⊆ Y from
        fun hu => hh (Subset.antisymm hu hz))
      obtain ⟨S,m,_,hs⟩ := h.back.linked i (by rw [cut dx];exact mem_sdiff.mpr ⟨hi,hi'⟩)
      exact ⟨S,m,hs.swap⟩
    obtain ⟨i,hi,hi'⟩ := not_subset.mp hz
    obtain ⟨S,m,_,hs⟩ := h.go.linked i (by rw [cut dy];exact mem_sdiff.mpr ⟨hi,hi'⟩)
    exact ⟨S,m,hs⟩
  obtain ⟨S,m,hs⟩ := hw
  have ha := h.swap.pairs hs.swap; have hb := h.pairs hs
  rw [cut dx] at ha
  rw [cut dy] at hb
  rw [tag,tag,chosen h hs hy,chosen h.swap hs.swap hx,common ha hb]

end Erdos749.Moment.Clasp
