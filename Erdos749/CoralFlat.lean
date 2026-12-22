import Erdos749.CoralSize

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B C D L R M N : ℕ}

def flat (x : ZMod R × ZMod L) : ZMod (R*L) := ↑(x.1.val + R*x.2.val)

def unroll (x : ZMod (R*L)) : ZMod R × ZMod L := (↑x.val,↑(x.val/R))

def pad (X : Finset (ZMod R × ZMod L)) := X.image flat

variable [NeZero R] [NeZero L]

lemma flat_lt (x : ZMod R × ZMod L) : x.1.val + R*x.2.val < R*L := by
  have h := Nat.mul_le_mul_left R x.2.val_lt
  rw [Nat.mul_succ] at h; have := x.1.val_lt; omega

lemma up (x : ZMod R × ZMod L) : unroll (flat x) = x := by
  rw [unroll,flat,ZMod.val_natCast_of_lt (flat_lt x),
    Nat.add_mul_div_left _ _ (NeZero.pos _),Nat.div_eq_of_lt x.1.val_lt]
  simp

lemma down (x : ZMod (R*L)) : flat (unroll x) = x := by
  have h : x.val/R < L := Nat.div_lt_of_lt_mul x.val_lt
  simp only [unroll,flat,ZMod.val_natCast_of_lt h,ZMod.val_natCast,Nat.mod_add_div,
    ZMod.natCast_zmod_val]

lemma flat_inj : Function.Injective (flat (R := R) (L := L)) :=
  Function.LeftInverse.injective up

lemma flat_sum (x y : ZMod R × ZMod L) :
    ∃ c ∈ ({0,1} : Finset ℕ), flat x + flat y = flat (x+y) + (↑(R*c) : ZMod (R*L)) := by
  have carry (x y : ZMod R) :
      ∃ c ∈ ({0,1} : Finset ℕ), x.val+y.val = (x+y).val+R*c := by
    refine ⟨(x.val+y.val)/R,?_,by rw [ZMod.val_add,Nat.mod_add_div]⟩
    have hh := Nat.div_lt_of_lt_mul (show x.val + y.val < R * 2 by
      have := x.val_lt; have := y.val_lt; omega)
    simp only [mem_insert,mem_singleton]
    generalize (x.val+y.val)/R = w at hh ⊢
    omega
  obtain ⟨c,hc,he⟩ := carry x.1 y.1
  refine ⟨c,hc,?_⟩
  have H : ((↑(R*(x.2.val+y.2.val)) : ZMod (R*L))) = ↑(R*(x.2+y.2).val) := by
    rw [ZMod.val_add]
    exact (ZMod.natCast_eq_natCast_iff ..).mpr ((Nat.mod_modEq _ _).symm.mul_left' _)
  rw [flat,flat,flat,Prod.fst_add,Prod.snd_add,← Nat.cast_add,← Nat.cast_add]
  rw [show (x.1.val+R*x.2.val)+(y.1.val+R*y.2.val) =
     (x.1+y.1).val + R*(x.2.val+y.2.val) + R*c by rw [← add_assoc];linear_combination he]
  simp only [Nat.cast_add,H]

def carries (z : ZMod (R*L)) : Finset (ZMod R × ZMod L) :=
  ({0,1} : Finset ℕ).image (fun c => unroll (z-↑(R*c)))

omit [NeZero R] [NeZero L] in
lemma carries_le (z : ZMod (R*L)) : (carries z).card ≤ 2 :=
  card_image_le.trans ((card_insert_le ..).trans (by simp))

lemma carry_mem (x y : ZMod R × ZMod L) : x+y ∈ carries (flat x + flat y) := by
  obtain ⟨c,hc,he⟩ := flat_sum x y
  exact mem_image.mpr ⟨c,hc,by rw [he,add_sub_cancel_right,up]⟩

theorem pad_bound {X Y : Finset (ZMod R × ZMod L)} (h : Bound X Y B) :
    Bound (pad X) (pad Y) (2*B) := by
  intro t
  let f (z : ZMod R × ZMod L) := pad (meet X Y z)
  have he : meet (pad X) (pad Y) t ⊆ (carries t).biUnion f := by
    intro w hw
    obtain ⟨hl,hr⟩ := mem_meet.mp hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
    obtain ⟨y,hy,hy'⟩ := mem_image.mp hr
    refine mem_biUnion.mpr ⟨x+y,?_,mem_image.mpr
      ⟨x,mem_meet.mpr ⟨hx,by simpa⟩,rfl⟩⟩
    simpa [hy'] using carry_mem x y
  exact (card_le_card he).trans ((card_biUnion_le_card_mul _ _ _
    (fun z _ => card_image_le.trans (h z))).trans (Nat.mul_le_mul_right _ (carries_le t)))

end Erdos749.Coral
