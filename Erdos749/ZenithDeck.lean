import Erdos749.SextetRows

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Zenith

open Mosaic Quint Localize Sextet
variable {P X Y Z D A B U S T F J : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


/-- A known sum is priced by its convolution mass, not by the sum of all
squared vertex probabilities through the horizon. -/
def knownPairs (P : V) :=
  ((values P).sigma slots).image (fun z => ({z.2,z.1-z.2}:V))

def bonus (a : Coin) (P : V) (i : ℕ) :=
  (book (insert i P) ×ˢ book (insert i P)).filter fun z =>
    z.1 ≠ i ∧ z.2 ≠ i ∧ z.2 ≠ z.1 ∧ a.p z.1 ≤ a.p i ∧ a.p z.2 ≤ a.p i

def triple (z : Σ _ : ℕ, ℕ × ℕ) : V := {z.1,z.2.1,z.2.2}
def triples (a : Coin) (P : V) (N : ℕ) :=
  ((range N).sigma (bonus a P)).image triple

def forcedSet (P : V) := (book P).image (fun i => ({i}:V))
def light (a : Coin) (P : V) (N : ℕ) := forcedSet P ∪ triples a P N
def deck (a : Coin) (P : V) (N : ℕ) := light a P N ∪ knownPairs P

lemma holds_pair (hne : j ≠ i) (hs : i+j ∈ values P) : ({i,j}:V) ∈ knownPairs P := by
  rcases Nat.lt_or_gt_of_ne hne with h|h
  · refine mem_image.mpr ⟨⟨i+j,j⟩,mem_sigma.mpr ⟨hs,mem_range.mpr (by dsimp;omega)⟩,?_⟩
    simp [pair_comm]
  refine mem_image.mpr ⟨⟨i+j,i⟩,mem_sigma.mpr ⟨hs,mem_range.mpr (by dsimp;omega)⟩,?_⟩
  simp

lemma holds_single (hi : i ∈ book P) : ({i}:V) ∈ forcedSet P := mem_image_of_mem _ hi

lemma holds_triple (hi : i < N) (hj : j ∈ book (insert i P)) (hk : k ∈ book (insert i P))
    (hji : j ≠ i) (hki : k ≠ i) (hkj : k ≠ j) (hj' : a.p j ≤ a.p i)
    (hk' : a.p k ≤ a.p i) : ({i,j,k}:V) ∈ triples a P N :=
  mem_image.mpr ⟨⟨i,j,k⟩,mem_sigma.mpr ⟨mem_range.mpr hi,
    mem_filter.mpr ⟨mem_product.mpr ⟨hj,hk⟩,hji,hki,hkj,hj',hk'⟩⟩,rfl⟩

lemma deck_size (hx : X ∈ deck a P N) : X.Nonempty ∧ X.card ≤ 3 := by
  rcases mem_union.mp hx with hh|hh
  · rcases mem_union.mp hh with g|g
    · obtain ⟨i,_,rfl⟩ := mem_image.mp g
      simp
    · obtain ⟨z,_,rfl⟩ := mem_image.mp g
      exact ⟨insert_nonempty _ _,(card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)⟩
  obtain ⟨z,_,rfl⟩ := mem_image.mp hh
  exact ⟨insert_nonempty _ _,card_le_two.trans (by decide)⟩

lemma book_mono (h : P ⊆ X) : book P ⊆ book X := by
  have hh := values_mono h
  have he : menu P ⊆ menu X :=
    union_subset_union (union_subset_union h (image₂_subset hh h)) (image_mono _ hh)
  exact union_subset_union he (image_mono _ (image₂_subset (image₂_subset hh h) h))

def Twice (P D : V) := ∃ i ∈ D, ∃ j ∈ D, j ≠ i ∧ i ∈ book P ∧ j ∈ book P

/-- At every remaining subset a given point is either cheap, belongs
to a known pair, or some simultaneous triple can be taken. -/
def Routine (a : Coin) (P D : V) (N : ℕ) : Prop :=
  ∀ i ∈ D, i ∈ book P ∨ (∃ j ∈ D, j ≠ i ∧ i+j ∈ values P) ∨ ∃ Z ∈ triples a P N, Z ⊆ D

def Sweep (a : Coin) (P D : V) (N : ℕ) :=
  ∀ Q B : V, P ⊆ Q → B ⊆ D → D ⊆ Q ∪ B → Routine a Q B N

lemma sweep_next (h : Sweep a P D N) (X : V) : Sweep a (P ∪ X) (D \ X) N := by
  intro Q B hp hb hd
  refine h Q B (subset_union_left.trans hp) (hb.trans sdiff_subset) ?_
  intro i hi
  by_cases hh : i ∈ X
  · exact mem_union_left _ (hp (mem_union_right _ hh))
  exact hd (mem_sdiff.mpr ⟨hi,hh⟩)

lemma sweep_first (h : Sweep a P D N) : Routine a P D N :=
  h P D (subset_refl _) (subset_refl _) subset_union_right

end Erdos749.Moment.Zenith
