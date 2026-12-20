import Erdos749.HarborCoverage

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Harbor
open Trellis

open scoped BigOperators
open Function
variable {G : Type} [AddCommGroup G] {s t : Finset G} {x y z : G} {C k v : ℕ}

variable {α β ι : Type}

/-- Regrouping by a bounded menu of labels. -/
lemma by_parts (X : Finset α) (f : α → β) (Y : Finset β)
    (h : ∀ a ∈ X, f a ∈ Y) (r : β → ℕ)
    (hr : ∀ b ∈ Y, (cell X f b).card ≤ r b) :
    X.card ≤ ∑ b ∈ Y, r b := by
  have he : X.card = ∑ b ∈ Y, (cell X f b).card := card_eq_sum_card_fiberwise h
  exact he.le.trans (sum_le_sum hr)

lemma by_cover (X : Finset α) (L : Finset ι) (D : ι → Finset α)
    (h : ∀ a ∈ X, ∃ i ∈ L, a ∈ D i) :
    X.card ≤ ∑ i ∈ L, (D i).card := by
  exact le_trans (card_le_card (show X ⊆ L.biUnion D from
    fun a ha => mem_biUnion.mpr (h a ha))) (card_biUnion_le ..)

lemma by_bound (X : Finset α) (L : Finset ι) (r : ℕ) (D : ι → Finset α)
    (h : ∀ a ∈ X, ∃ i ∈ L, a ∈ D i) (hd : ∀ i ∈ L, (D i).card ≤ r) :
    X.card ≤ L.card * r := by
  exact (by_cover X L D h).trans (by simpa using sum_le_sum hd)

lemma mixed_symm (s t : Finset G) (z : G) : mixed s t z = mixed t s z := by
  have h (s t : Finset G) : mixed s t z ≤ mixed t s z := by
    refine card_le_card_of_injOn (fun a => z-a) ?_ (Equiv.subLeft z).injective.injOn
    intro x hx
    obtain ⟨hs,ht⟩ := mem_meet.mp hx
    exact mem_meet.mpr ⟨ht,by simpa⟩
  exact le_antisymm (h s t) (h t s)

lemma mixed_mono {s' t' : Finset G} (hs : s ⊆ s') (ht : t ⊆ t') :
    mixed s t z ≤ mixed s' t' z :=
  card_le_card fun _ h => mem_meet.mpr ⟨hs (mem_meet.mp h).1, ht (mem_meet.mp h).2⟩

lemma mixed_union (s t r : Finset G) (z : G) :
    mixed s (t ∪ r) z ≤ mixed s t z + mixed s r z := by
  apply le_trans _ (card_union_le (meet s t z) (meet s r z))
  apply card_le_card
  intro x hx
  obtain ⟨hs,hu⟩ := mem_meet.mp hx
  exact mem_union.mpr ((mem_union.mp hu).imp
    (fun h => mem_meet.mpr ⟨hs,h⟩) (fun h => mem_meet.mpr ⟨hs,h⟩))

lemma mixed_sum (D : Family G k) (s : Finset G) (z : G) :
    mixed (gather D) s z ≤ ∑ i, mixed (D i) s z := by
  apply by_cover (meet (gather D) s z) univ (fun i => meet (D i) s z)
  intro x hx
  obtain ⟨hg,hs⟩ := mem_meet.mp hx
  obtain ⟨i,hi,hm⟩ := mem_biUnion.mp hg
  exact ⟨i,hi,mem_meet.mpr ⟨hm,hs⟩⟩

lemma mixed_single (D : Family G k) (s : Finset G) (z : G)
    (h : ∀ i, mixed (D i) s z ≤ C) :
    mixed (gather D) s z ≤ 2*k*C :=
  (mixed_sum D s z).trans (by simpa [Tags] using sum_le_sum (s := univ) (fun i _ => h i))

lemma mixed_self (D : Family G k) (h : ∀ i j, Bound (D i) (D j) C) :
    Bound (gather D) (gather D) (2*k*(2*k*C)) := by
  intro z
  apply mixed_single
  intro i
  rw [mixed_symm]
  exact mixed_single D _ z fun j => h j i z

lemma paint_cap {D : Family G k} (h : ∀ i j, Bound (D i) (D j) C) (u : Phase G k) :
    ∀ i j, Bound (paint D u i) (paint D u j) C := by
  intro i j z
  exact (mixed_shift_le _ _ _ _ z).trans (h i j _)

end Erdos749.Harbor
