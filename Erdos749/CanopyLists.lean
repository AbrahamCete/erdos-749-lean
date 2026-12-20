import Erdos749.OrchardTables

open Finset Real Filter AdditiveCombinatorics Erdos749.Orchard
open scoped Classical Topology
noncomputable section
namespace Erdos749.Canopy

/-! A factorial-moment estimate by exposing one distinct hit at a time.
No independence of different hits is assumed. -/

variable {A B : Type} {X S : Finset A} {R : Finset B} {U Y : Finset A} {V : Finset B}
  {P : A → B → Prop} {k m L C : ℕ}

theorem reset [Zero B] {E F : Finset (A → B)}
    (h : E ⊆ tables X R) (hs : S ⊆ X)
    (he : ∀ f ∈ E, ∀ g ∈ E, ∀ i ∈ S, f i = g i)
    (hf : ∀ f ∈ E, ∀ g ∈ tables X R, (∀ i ∉ S, f i = g i) → g ∈ F) :
    E.card * R.card ^ S.card ≤ F.card := by
  let merge (b : (A → B) × (A → B)) (i : A) := if i ∈ S then b.2 i else b.1 i
  rw [← tables_card, ← card_product]
  apply card_le_card_of_injOn merge
  · intro b hb
    obtain ⟨hb1, hb2⟩ := mem_product.mp hb
    have hh := tables_mem.mp (h hb1)
    have hh' := tables_mem.mp hb2
    apply hf _ hb1
    · apply tables_mem.mpr
      constructor
      · intro i hi
        unfold merge
        split
        next hs => exact hh'.1 _ hs
        next => exact hh.1 i hi
      · intro i hi
        have hn : i ∉ S := fun hi' => hi (hs hi')
        simp [merge, hn, hh.2 _ hi]
    · intro i hi
      simp [merge, hi]
  · intro b hb c hc eq
    obtain ⟨hb1, hb2⟩ := mem_product.mp hb
    obtain ⟨hc1, hc2⟩ := mem_product.mp hc
    apply Prod.ext
    · ext i
      by_cases hi : i ∈ S
      · exact he _ hb1 _ hc1 _ hi
      · simpa [merge, hi] using congrFun eq i
    · ext i
      by_cases hi : i ∈ S
      · simpa [merge, hi] using congrFun eq i
      · rw [(tables_mem.mp hb2).2 _ hi, (tables_mem.mp hc2).2 _ hi]

def past (V : Finset B) (P : A → B → Prop) (Y : Finset A) :=
  V.filter fun f => ∀ y ∈ Y, P y f

def heavy (U : Finset A) (V : Finset B) (P : A → B → Prop) (m : ℕ) :=
  V.filter fun f => m ≤ (U.filter fun x => P x f).card

lemma in_past {f : B} : f ∈ past V P Y ↔ f ∈ V ∧ ∀ y ∈ Y, P y f := mem_filter
lemma in_heavy {f : B} : f ∈ heavy U V P m ↔
    f ∈ V ∧ m ≤ (U.filter fun x => P x f).card := mem_filter

lemma past_step (hm : Y.card < m) :
    heavy U (past V P Y) P m ⊆ (U \ Y).biUnion fun x =>
      heavy U (past V P (insert x Y)) P m := by
  intro f hf
  obtain ⟨hf, hh⟩ := in_heavy.mp hf
  obtain ⟨hf, he⟩ := in_past.mp hf
  have hn : ¬ (U.filter fun x => P x f) ⊆ Y :=
    fun h => hm.not_ge (hh.trans (card_le_card h))
  obtain ⟨x, hx, hx'⟩ := not_subset.mp hn
  obtain ⟨hx, h'⟩ := mem_filter.mp hx
  exact mem_biUnion.mpr ⟨x, mem_sdiff.mpr ⟨hx,hx'⟩, in_heavy.mpr
    ⟨in_past.mpr ⟨hf, by simpa only [forall_mem_insert] using And.intro h' he⟩, hh⟩⟩

theorem heavy_bound (hb : ∀ Y ⊆ U, Y.card < m →
    (∑ x ∈ U \ Y, (past V P (insert x Y)).card) * L ≤ (past V P Y).card * C) :
    (heavy U V P m).card * L ^ m ≤ V.card * C ^ m := by
  have h (k : ℕ) (Y : Finset A) (hu : Y ⊆ U) (hk : k + Y.card = m) :
      (heavy U (past V P Y) P m).card * L ^ k ≤ (past V P Y).card * C ^ k := by
    induction k generalizing Y with
    | zero =>
      simpa only [pow_zero, mul_one] using
        (card_le_card (show heavy U (past V P Y) P m ⊆ past V P Y from filter_subset _ _))
    | succ k ih =>
      have hm : Y.card < m := by omega
      apply (Nat.mul_le_mul_right _ ((card_le_card
        (past_step (U := U) (V := V) (P := P) hm)).trans card_biUnion_le)).trans
      rw [pow_succ, ← mul_assoc, Finset.sum_mul]
      have hs := sum_le_sum (s := U \ Y) (fun x hx =>
        ih (insert x Y) (insert_subset (mem_sdiff.mp hx).1 hu)
          (by rw [card_insert_of_notMem (mem_sdiff.mp hx).2]; omega))
      apply (Nat.mul_le_mul_right L hs).trans
      rw [← Finset.sum_mul, mul_right_comm, pow_succ', ← mul_assoc]
      exact Nat.mul_le_mul_right _ (hb Y hu hm)
  simpa [past] using h m ∅ (empty_subset _) (by simp)

end Erdos749.Canopy
