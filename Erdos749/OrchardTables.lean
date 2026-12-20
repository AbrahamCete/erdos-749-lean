import Erdos749.OrchardPrice

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {A B I : Type} [Zero B] {X S : Finset A} {R : Finset B} {f : A → B}

def extend (X : Finset A) (R : Finset B) (g : X → R) : A → B :=
  fun i => if h : i ∈ X then (g ⟨i, h⟩).val else 0

def tables (X : Finset A) (R : Finset B) : Finset (A → B) :=
  univ.image (extend X R)

lemma extend_inj (X : Finset A) (R : Finset B) : Function.Injective (extend X R) := by
  intro g h eq
  ext i
  simpa [extend] using congrFun eq i.val

lemma tables_card (X : Finset A) (R : Finset B) : (tables X R).card = R.card ^ X.card := by
  rw [tables, card_image_of_injective _ (extend_inj _ _), card_univ, Fintype.card_fun,
    Fintype.card_coe, Fintype.card_coe]

lemma tables_mem : f ∈ tables X R ↔ (∀ i ∈ X, f i ∈ R) ∧ (∀ i ∉ X, f i = 0) := by
  constructor
  · intro h
    obtain ⟨g, -, rfl⟩ := mem_image.mp h
    exact ⟨fun i hi => by simpa only [extend, hi, ↓reduceDIte] using (g ⟨i, hi⟩).property,
      fun i hi => by simp [extend, hi]⟩
  · rintro ⟨h, h'⟩
    refine mem_image.mpr ⟨fun i => ⟨_, h i.val i.property⟩, mem_univ _, ?_⟩
    ext i
    by_cases hi : i ∈ X <;> simp [extend, hi, h']

lemma tables_pos (X : Finset A) (hR : R.Nonempty) : 0 < (tables X R).card := by
  rw [tables_card]
  exact pow_pos (card_pos.mpr hR) _

/-- Erasing a list of specified keys. One does not need to prescribe the
values explicitly: constancy of their joint restriction is enough. -/
theorem forget {E : Finset (A → B)} (h : E ⊆ tables X R) (hs : S ⊆ X)
    (he : ∀ f ∈ E, ∀ g ∈ E, ∀ i ∈ S, f i = g i) :
    E.card * R.card ^ S.card ≤ (tables X R).card := by
  let erase (f : A → B) (i : A) := if i ∈ S then 0 else f i
  have hc : E.card ≤ (tables (X \ S) R).card := by
    refine card_le_card_of_injOn erase ?_ ?_
    · intro f hf
      rw [mem_coe, tables_mem]
      have hh := tables_mem.mp (h hf)
      constructor
      · intro i hi
        obtain ⟨ha, hb⟩ := mem_sdiff.mp hi
        simpa [erase, hb] using hh.1 i ha
      · intro i hi
        by_cases hb : i ∈ S
        · simp [erase, hb]
        · have ha : i ∉ X := fun e => hi (mem_sdiff.mpr ⟨e, hb⟩)
          simp [erase, hb, hh.2 _ ha]
    · intro f hf g hg h'
      ext i
      by_cases hi : i ∈ S
      · exact he _ hf _ hg _ hi
      · simpa [erase, hi] using congrFun h' i
  apply (Nat.mul_le_mul_right _ hc).trans
  rw [tables_card, tables_card, ← pow_add, card_sdiff_of_subset hs,
    Nat.sub_add_cancel (card_le_card hs)]

omit [Zero B] in
lemma union_bound {J : Type} {Y : Finset J} {U : J → Finset B} {M L : ℕ}
    (h : ∀ i ∈ Y, (U i).card * M ≤ L) :
    (Y.biUnion U).card * M ≤ Y.card * L := by
  apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
  rw [Finset.sum_mul]
  simpa using sum_le_card_nsmul Y _ L h

omit [Zero B] in
lemma split_bound {J : Type} {Y : Finset J} {f : J → B} {M : ℕ}
    (h : ∀ b ∈ Y.image f, (Y.filter fun i => f i = b).card ≤ M) :
    Y.card ≤ (Y.image f).card * M := by
  have hx : Set.MapsTo f Y (Y.image f) := fun _ hi => mem_image_of_mem _ hi
  rw [card_eq_sum_card_fiberwise hx]
  simpa using sum_le_card_nsmul _ _ M h

end Erdos749.Orchard
