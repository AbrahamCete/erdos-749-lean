import Erdos749.LagoonLanes

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Lagoon
open Trellis (Bound mixed mem_meet meet)
open Coral
open Real (exp log)


variable {a b c d h i j k l m n p r s t u v w B D E K L P Q T R M N : ℕ}

variable [NeZero R]

def Level (R : ℕ) (X : Finset ℕ) (B : ℕ) :=
  Lanes (fun x => x % R) X B ∧ Lanes (fun x => x / R) X B

lemma flat_level {X : Finset (Room R)} (hx : ∀ b, Lanes (leg b) X B) :
    Level R ((pad X).image ZMod.val) B := by
  rw [pad,image_image]
  constructor
  · apply (hx false).image _ (fun n : ℕ => (n : ZMod R))
    intro x _
    change ((((flat x).val % R : ℕ) : ZMod R)) = x.1
    rw [flat,ZMod.val_natCast_of_lt (flat_lt x),Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt x.1.val_lt,ZMod.natCast_zmod_val]
  · apply (hx true).image _ (fun n : ℕ => (n : ZMod R))
    intro x _
    exact Canyon.high_encode x

lemma turn (x : Room R) : flat x + (-↑R : ZMod (R*R)) =
    flat (x+(0,-1)) := by
  have hh : (↑(R*(x.2.val+(-1 : ZMod R).val)) : ZMod (R*R)) = ↑(R*(x.2+(-1)).val) := by
    rw [ZMod.val_add]
    exact (ZMod.natCast_eq_natCast_iff ..).mpr ((Nat.mod_modEq _ _).symm.mul_left' _)
  have he : (↑(R*(-1 : ZMod R).val) : ZMod (R*R)) = -↑R := by
    apply eq_neg_of_add_eq_zero_left
    have hu : ((-1 : ZMod R).val+1) ≡ 0 [MOD R] :=
      (ZMod.natCast_eq_natCast_iff ..).mp (by simp)
    have hv := (ZMod.natCast_eq_natCast_iff ..).mpr (hu.mul_left' R)
    rw [Nat.mul_add,Nat.mul_one,Nat.cast_add,Nat.mul_zero,Nat.cast_zero] at hv
    exact hv
  rw [flat,flat,Prod.fst_add,Prod.snd_add,add_zero,←he]
  rw [Nat.cast_add,Nat.cast_add (x.1.val),←hh,Nat.mul_add,Nat.cast_add,add_assoc]

lemma plate_rail (X : Finset (Room R)) :
    plate X ⊆ pad (Trident.spreadBy ({0,(0,-1)} : Finset (Room R)) X) := by
  intro z hz
  obtain ⟨y,hy,hy'⟩ := Trident.spread_mem.mp hz
  obtain ⟨x,hx,he⟩ := mem_image.mp hy'
  rcases mem_insert.mp hy with rfl|hy
  · rw [sub_zero] at he
    exact mem_image.mpr ⟨x,Trident.spread_mem.mpr ⟨0,mem_insert_self ..,by rwa [sub_zero]⟩,he⟩
  rw [mem_singleton.mp hy] at he
  exact mem_image.mpr ⟨x+(0,-1),Trident.spread_mem.mpr
    ⟨_,mem_insert_of_mem (mem_singleton_self _),by rwa [add_sub_cancel_right]⟩,
    by rw [←turn,he,sub_add_cancel]⟩

theorem anchor (c : Cyclic m R) (h : 2 ∣ R) :
    Level R ((plate (c.crown h)).image ZMod.val) 64 := by
  let D := ({0,(0,-1)} : Finset (Room R))
  have H : ∀ b, Lanes (leg b) (Trident.spreadBy D (c.crown h)) 64 :=
    fun b => ((crown_lanes c h b).pushed _ D (fun _ _ => by cases b <;> rfl)).mono
      (Subset.refl _) (Nat.mul_le_mul_right _ (show D.card ≤ 2 from card_le_two))
  have hh := flat_level H
  exact ⟨hh.1.mono (image_subset_image (plate_rail _)) le_rfl,
    hh.2.mono (image_subset_image (plate_rail _)) le_rfl⟩

end Erdos749.Lagoon
