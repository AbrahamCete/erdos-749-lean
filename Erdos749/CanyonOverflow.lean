import Erdos749.CanyonFrame

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Canyon
open Trellis Reef
open Real (exp log)


variable {a b c d h i j k l m n p r s t u v w B D E K L P Q R M N : ℕ}

variable {I J : Type} [Fintype I] [NeZero P] {q T : ℝ} {β : Book I B q}
    {X : I → Finset (ZMod P)}

omit [NeZero P] in
lemma Shield.cut (hc : Shield β X d h a T) (i : I)
    (hi : β.m i ≤ a) (ht : T ≤ 2^(a-β.m i)) :
    left (X i) (β.Y i) (β.z i) ≤ floorCost q d + 1 := by
  apply (hc.stay i).trans
  rw [after hi,mul_one_div]
  exact add_le_add_right ((div_le_iff₀ (by positivity)).mpr (by rwa [one_mul])) _

def points (X : Finset (ZMod P)) := X.image ZMod.val
lemma point_mem {U : Finset (ZMod P)} {x : ℕ} (h : x ∈ points U) : x < P ∧ (x:ZMod P) ∈ U := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  exact ⟨z.val_lt,by rwa [ZMod.natCast_zmod_val]⟩

lemma point_size (U : Finset (ZMod P)) : (points U).card = U.card :=
  card_image_of_injective _ (ZMod.val_injective P)

lemma point_price {U V : Finset (ZMod P)} (h : Bound U V B) :
    Calm P (points U) (points V) B :=
  calm_of_bound (fun _ hx => (point_mem hx).1) (fun _ hx => (point_mem hx).1)
    (fun _ hx => (point_mem hx).2) (fun _ hx => (point_mem hx).2) h

lemma receipted (U : Finset (ZMod P)) (Y : Finset ℕ) (z : ℕ) :
    ((receipts P (points U) Y z).card : ℝ) ≤ left U Y (z%P) := by
  rw [left_size]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.snd
  · intro p hp
    obtain ⟨⟨hx,hy⟩,he⟩ := receipts_mem.mp hp
    refine mem_filter.mpr ⟨hy,?_⟩
    rw [wanted,ZMod.natCast_mod,← (ZMod.natCast_eq_natCast_iff ..).mpr he,
      Nat.cast_add,add_sub_cancel_right]
    exact (point_mem hx).2
  intro p hp t ht he
  obtain ⟨⟨hx,-⟩,hp'⟩ := receipts_mem.mp hp
  obtain ⟨⟨hy,-⟩,ht'⟩ := receipts_mem.mp ht
  rw [he] at hp'
  exact Prod.ext ((hp'.trans ht'.symm).add_right_cancel' _ |>.eq_of_lt_of_lt
    (point_mem hx).1 (point_mem hy).1) he

omit [NeZero P] in
lemma Frame.stop (F : Frame J P d h) (β : Book I B q) (who : I → J) :
    ∃ v, ∀ i, β.m i ≤ F.width →
      F.toll * baseCost q B h ≤ 2^(F.width-β.m i) →
      left (F.patch v (who i)) (β.Y i) (β.z i) ≤ floorCost q d + 1 := by
  obtain ⟨v,hv⟩ := F.post β who
  exact ⟨v,hv.cut⟩

variable [Fintype J]

/-- At every old width and all targets, one common choice of tables for
all columns. There is no overlap or regularity assumption on old grids. -/
theorem Frame.avoid (F : Frame J P d h) (Y : I → Finset ℕ) (m : I → ℕ)
    (hc : ∀ i, Resident (2*m i) B (Y i))
    (hl : log ((Fintype.card I : ℝ) * Fintype.card J * P) ≤ q) (hq : 1 ≤ q) :
    ∃ v, ∀ i, m i ≤ F.width →
      F.toll * baseCost q B h ≤ 2^(F.width-m i) →
      ∀ j, Calm P (points (F.patch v j)) (Y i) (⌈floorCost q d⌉₊+1) := by
  let β : Book ((I × J) × Fin P) B q := {
    Y := fun t => Y t.1.1
    z := fun t => t.2.val
    m := fun t => m t.1.1
    old := fun t => hc t.1.1
    price := by simpa only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] using hl
    rate := hq }
  obtain ⟨v,hv⟩ := F.stop β (fun t => t.1.2)
  refine ⟨v,fun i hi ht j z => ?_⟩
  have hh := hv ((i,j),⟨z%P,Nat.mod_lt _ (NeZero.pos P)⟩) hi ht
  have he := (receipted (F.patch v j) (Y i) z).trans hh
  exact_mod_cast he.trans (add_le_add_left (Nat.le_ceil _) _)

end Erdos749.Canyon
