import Erdos749.CoralLens

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

variable {a b d h i j k l m n p r s t u v w D M N : ℕ}

abbrev Ray (d m : ℕ) := Fin (spread d m) × Fin m
abbrev Slot (ι : Type) (d m : ℕ) := Σ _ : ι, Ray d m

namespace Pace
variable (q : Pace) {ι : Type}

def value (hd : 0 < d) (c : Slot ι d m → S) (i : ι) (x : S) :=
  ∑ r : Ray d m, (q.read hd r.1.val x)^r.2.val * c ⟨i,r⟩

lemma value_cell (hd : 0 < d) {c : Slot ι d m → S} (hc : ∀ a, c a ∈ q.field 1)
    (i : ι) {x : S} (hx : x ∈ q.field d) : q.value hd c i x ∈ q.field 1 := by
  apply Subfield.sum_mem; intro r _
  exact Subfield.mul_mem _ (Subfield.pow_mem _ (q.read_cell hd hx _) _) (hc _)

/-- Fix the level at a whole finite sample. Exactly one previously unknown
coefficient can be recovered per distinct sample point. -/
theorem erase (hd : 0 < d) (c : Slot ι d m → S) (i : ι) {b : S}
    {Z : Finset S} (hz : Z.card ≤ m) (hv : ∀ x ∈ Z, q.value hd c i x = b) :
    ∃ B : Finset (Ray d m), B.card = Z.card ∧
      ∀ L : Subfield S, (∀ a ∈ q.kit hd, a ∈ L) → (∀ x ∈ Z, q.seen d L x) →
        b ∈ L → (∀ r ∉ B, c ⟨i,r⟩ ∈ L) → ∀ r, c ⟨i,r⟩ ∈ L := by
  obtain ⟨j,hj⟩ := q.lens hd hz
  let f (k : Fin Z.card) : Ray d m := (j,k.castLE hz)
  have hf : Function.Injective f := by
    intro k l he
    exact Fin.ext (congrArg (fun z : Ray d m => z.2.val) he)
  let B := univ.image f
  refine ⟨B, by rw [show B = _ from rfl,card_image_of_injective _ hf,card_univ,
    Fintype.card_fin], ?_⟩
  intro L hk hX hb hC
  have res (x : S) (hx : x ∈ Z) :
      (∑ k : Fin Z.card, (q.read hd j.val x)^k.val * c ⟨i,f k⟩) ∈ L := by
    let g (r : Ray d m) := (q.read hd r.1.val x)^r.2.val * c ⟨i,r⟩
    have hr : ∑ r ∈ B, g r = b - ∑ r ∈ (univ \ B), g r := by
      rw [eq_sub_iff_add_eq,add_comm,sum_sdiff (subset_univ B)]
      exact hv x hx
    have hr' : (∑ r ∈ B, g r) ∈ L := by
      rw [hr]
      refine L.sub_mem hb (L.sum_mem ?_)
      intro r hr
      exact L.mul_mem (L.pow_mem (q.read_mem hd hk (hX x hx) _) _)
        (hC _ (mem_sdiff.mp hr).2)
    rw [show B = univ.image f from rfl,sum_image hf.injOn] at hr'
    exact hr'
  let e : Fin Z.card ≃ Z := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe])
  have he : Function.Injective (fun y => q.read hd j.val (e y).val) :=
    fun a b h => e.injective (Subtype.ext (hj (e a).property (e b).property h))
  have hs : ∀ k : Fin Z.card, c ⟨i,f k⟩ ∈ L :=
    undo he (fun y => q.read_mem hd hk (hX _ (e y).property) j.val)
      (c := fun k => c ⟨i,f k⟩) fun y => res _ (e y).property
  intro r
  by_cases h : r ∈ B
  · obtain ⟨k,-,rfl⟩ := mem_image.mp h
    exact hs k
  · exact hC r h

end Pace

end Erdos749.Coral
