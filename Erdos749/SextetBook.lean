import Erdos749.MosaicCone

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Sextet

open Mosaic Quint Localize
variable {P X Y Z D A B U S T F J : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

/-- Values costing at most one small vertex weight, after the points of P
have been exposed. Half-differences are needed for two competing pairings. -/
def book (P : V) :=
  menu P ∪ ((image₂ (· - ·) (image₂ (· + ·) (values P) P) P).image (· / 2))

lemma sum_known (hi : i ∈ P) (hj : j ∈ P) (he : i+j=n) : n ∈ values P :=
  mem_image₂.mpr ⟨i,hi,j,hj,he⟩

lemma listed (hi : i ∈ P) : i ∈ book P :=
  mem_union_left _ (mem_union_left _ (mem_union_left _ hi))

lemma mate (hn : n ∈ values P) (hi : i ∈ P) (he : j+i=n) : j ∈ book P := by
  by_contra hh
  exact away_sum (show j ∉ menu P from fun h => hh (mem_union_left _ h)) hn hi he

lemma centre (hn : n ∈ values P) (he : i+i=n) : i ∈ book P := by
  by_contra hh
  exact away_diag (show i ∉ menu P from fun h => hh (mem_union_left _ h)) hn he

lemma half_diff (hn : n ∈ values P) (hi : i ∈ P) (hj : j ∈ P)
    (he : 2*k+j=n+i) : k ∈ book P := by
  have hx : n+i ∈ image₂ (· + ·) (values P) P :=
    mem_image₂.mpr ⟨_,hn,_,hi,rfl⟩
  have hh : n+i-j ∈ image₂ (· - ·) (image₂ (· + ·) (values P) P) P :=
    mem_image₂.mpr ⟨_,hx,_,hj,rfl⟩
  exact mem_union_right _ (mem_image.mpr ⟨_,hh,by omega⟩)

lemma book_count (h : P.card ≤ 32) : (book P).card ≤ 2000000 := by
  have hx : (values P).card ≤ 1024 :=
    (card_image₂_le _ _ _).trans (Nat.mul_le_mul h h)
  apply (card_union_le _ _).trans
  have hh : (menu P).card ≤ P.card + (values P).card*P.card + (values P).card := by
    apply (card_union_le _ _).trans
    exact Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left
      (card_image₂_le _ _ _) _)) card_image_le
  have h1 := hh.trans (Nat.add_le_add (Nat.add_le_add h (Nat.mul_le_mul hx h)) hx)
  apply (Nat.add_le_add h1 (card_image_le.trans ((card_image₂_le _ _ _).trans
    (Nat.mul_le_mul ((card_image₂_le _ _ _).trans (Nat.mul_le_mul hx h)) h)))).trans
  decide

/-- A reversible prescription for a pair. This symmetric condition
allows an ℓ² price rather than a horizon times the largest atom squared. -/
def Mutual (P : V) (i j : ℕ) := j ∈ book (insert i P) ∧ i ∈ book (insert j P)

/-- Only need to find one affordable move at each subproblem. -/
def Move (P B : V) := ∃ i ∈ B, i ∈ book P ∨ ∃ j ∈ B, j ≠ i ∧ Mutual P i j

def Reach (P D : V) :=
  ∀ Q B : V, P ⊆ Q → B ⊆ D → D ⊆ Q ∪ B → B.Nonempty → Move Q B

lemma Reach.next (h : Reach P D) (A : V) : Reach (P ∪ A) (D \ A) := by
  intro Q B hp hb hd hn
  refine h Q B (subset_union_left.trans hp) (hb.trans sdiff_subset) ?_ hn
  intro i hi
  by_cases hh : i ∈ A
  · exact mem_union_left _ (hp (mem_union_right _ hh))
  exact hd (mem_sdiff.mpr ⟨hi,hh⟩)

lemma Reach.first (h : Reach P D) (hd : D.Nonempty) : Move P D :=
  h P D (subset_refl _) (subset_refl _) subset_union_right hd

def directed (P D : V) :=
  ∃ i ∈ D, ∃ j ∈ D, j ≠ i ∧ Mutual P i j ∧
    ∃ k ∈ D, k ≠ i ∧ k ≠ j ∧ k ∈ book (P ∪ {i,j})

def Singled (P D : V) := ∃ i ∈ D, i ∈ book P
def Burn (P D : V) := Singled P D ∨ directed P D

lemma bare (h : ¬ Burn P D) (hi : i ∈ D) : i ∉ book P :=
  fun hh => h (Or.inl ⟨i,hi,hh⟩)

lemma unspent (h : ¬ Burn P D) (hi : i ∈ D) (hj : j ∈ D)
    (hne : j ≠ i) (hh : Mutual P i j) (hk : k ∈ D)
    (hn : k ≠ i) (hm : k ≠ j) : k ∉ book (P ∪ {i,j}) :=
  fun ht => h (Or.inr ⟨i,hi,j,hj,hne,hh,k,hk,hn,hm,ht⟩)

lemma matched (hn : n ∈ values P) (he : i+j=n) : Mutual P i j :=
  ⟨mate (values_mono (subset_insert _ _) hn) (mem_insert_self _ _) (by omega),
   mate (values_mono (subset_insert _ _) hn) (mem_insert_self _ _) he⟩

end Erdos749.Moment.Sextet
