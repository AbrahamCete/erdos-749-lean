import Erdos749.LabelModel

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Label

/-!
Collapse a coordinate by keeping the least representative of each
remaining label vector. Taking the least is crucial: large slices at
different cutoffs can now all be charged to the *same* lower-dimensional
set, even if the value fixed on each slice changes with the cutoff.
-/

variable {α β : Type} {I : Finset α} {f : α → ℕ → β}
  {A F U X : Finset ℕ} {g i j r d s N b t : ℕ}

def shadow (A : Finset ℕ) (I : Finset α) (f : α → ℕ → β) :=
  A.filter fun x => ∀ y ∈ A, (∀ c ∈ I, f c x = f c y) → x ≤ y

lemma Model.reduced (h : Model A I f g) {J : Finset α} (hj : J ⊆ I) :
    Model (shadow A J f) J f g := by
  constructor
  · intro x hx y hy he
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    exact Nat.le_antisymm (hx' y hy he) (hy' x hx fun c hc => (he c hc).symm)
  · intro c hc a b
    obtain ⟨T,ht,hu⟩ := h.pal _ (hj hc) a b
    exact ⟨T,ht,fun x hx y hy => hu _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1⟩

lemma same_vector {x : ℕ} (hx : x ∈ A) (I : Finset α) (f : α → ℕ → β) :
    ∃ y ∈ shadow A I f, y ≤ x ∧ ∀ c ∈ I, f c x = f c y := by
  let S := A.filter fun y => ∀ c ∈ I, f c x = f c y
  have he : x ∈ S := mem_filter.mpr ⟨hx,fun _ _ => rfl⟩
  let y := S.min' ⟨x,he⟩
  have hy : y ∈ S := min'_mem _ _
  obtain ⟨hy,hs⟩ := mem_filter.mp hy
  refine ⟨y,mem_filter.mpr ⟨hy,?_⟩,min'_le _ _ he,hs⟩
  intro z hz h
  exact min'_le S z (mem_filter.mpr ⟨hz,fun c hc => (hs c hc).trans (h c hc)⟩)

lemma Model.slice (h : Model A I f g) {c : α} (v : β) (hf : F ⊆ front A i) :
    (F.filter fun x => f c x = v).card ≤ (front (shadow A (I.erase c) f) i).card := by
  let J := I.erase c
  let code (x : ℕ) (a : J) := f a x
  have hi : Set.InjOn code (F.filter fun x => f c x = v) := by
    intro x hx y hy he
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    apply h.sep _ (mem_inter.mp (hf hx)).1 _ (mem_inter.mp (hf hy)).1
    intro a ha
    by_cases hc : a = c
    · exact hc.symm ▸ (hx'.trans hy'.symm)
    · exact congrFun he ⟨a,mem_erase.mpr ⟨hc,ha⟩⟩
  rw [← card_image_of_injOn hi]
  refine (card_le_card ?_).trans (card_image_le (f := code))
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨ha,hb⟩ := mem_inter.mp (hf (mem_filter.mp hx).1)
  obtain ⟨y,hy,hl,hv⟩ := same_vector ha J f
  exact mem_image.mpr ⟨y,mem_inter.mpr ⟨hy,mem_range.mpr (hl.trans_lt (mem_range.mp hb))⟩,
    funext fun a => (hv _ a.property).symm⟩

lemma Model.aligned (h : Model A I f g) (c : α) (hf : F ⊆ front A i) :
    ((pairs F).filter fun p => f c p.1 = f c p.2).card ≤
      F.card * (front (shadow A (I.erase c) f) i).card := by
  let U := (pairs F).filter fun p => f c p.1 = f c p.2
  have he : Set.MapsTo (fun p : Pair => p.2) (↑U : Set Pair) (↑F : Set ℕ) := by
    intro p hp
    exact (mem_product.mp (mem_filter.mp hp).1).2
  rw [card_eq_sum_card_fiberwise he]
  calc
    _ ≤ ∑ _y ∈ F, (front (shadow A (I.erase c) f) i).card := by
      refine sum_le_sum fun y _ => le_trans ?_ (h.slice (c := c) (f c y) hf)
      refine card_le_card_of_injOn Prod.fst ?_ ?_
      · intro p hp
        obtain ⟨hp,hy⟩ := mem_filter.mp hp
        obtain ⟨hu,hh⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨(mem_product.mp hu).1,hh.trans (congrArg (f c) hy)⟩
      · intro p hp q hq he
        exact Prod.ext he ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
    _ = _ := by rw [sum_const,smul_eq_mul]

end Erdos749.Label
