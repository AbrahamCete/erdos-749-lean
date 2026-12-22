import Erdos749.CoralCrownCover

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B C D L R M N : ℕ}

open Orchard

def sectionAt (L : ℕ) (x : ZMod R) := (x.val : ZMod L)
def low (L : ℕ) (X : Finset (ZMod R)) := X.image (sectionAt L)

lemma section_eq [NeZero R] (h : L ∣ R) :
    (sectionAt (R := R) L) = ZMod.castHom h (ZMod L) := by
  funext x
  rw [ZMod.castHom_apply,ZMod.cast_eq_val]; rfl

lemma low_end [NeZero R] (X : Finset (ZMod R)) : low R X = X := by
  have he : sectionAt (R := R) R = id := funext ZMod.natCast_zmod_val
  rw [low,he,image_id]

lemma section_add [NeZero R] (h : L ∣ R) (x y : ZMod R) :
    sectionAt L (x+y) = sectionAt L x + sectionAt L y := by
  rw [section_eq h,map_add]

namespace Cyclic
variable [NeZero R] (c : Cyclic m R)

lemma echo {X : Finset F} (h : ∀ x ∈ X, x ≠ 0 ∧ x ∈ cell 3 m) :
    (c.part X).card = X.card := by
  rw [← card_image_of_injective _ c.inj]
  congr 1
  ext x
  constructor
  · intro hx; obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact c.letter.mp hi
  · intro hx; obtain ⟨i,rfl⟩ := c.onto x (h x hx).2 (h x hx).1
    exact mem_image.mpr ⟨i,c.letter.mpr hx,rfl⟩

def token (k : ℕ) (x : ZMod L) := c.w (↑(x.val * k) : ZMod R)

variable [NeZero L]

omit [NeZero R] in
lemma token_inj (hk : 0 < k) (h : L*k = R) :
    Function.Injective (c.token (L := L) k) := by
  intro x y he
  have hh := congrArg ZMod.val (c.inj he)
  rw [ZMod.val_natCast_of_lt ((Nat.mul_lt_mul_of_pos_right x.val_lt hk).trans_eq h),
    ZMod.val_natCast_of_lt ((Nat.mul_lt_mul_of_pos_right y.val_lt hk).trans_eq h)] at hh
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_right hk hh)

omit [NeZero L] in
lemma token_val (h : L*k = R) (x : ZMod R) :
    c.token k (sectionAt L x) = c.w x ^ k := by
  unfold token sectionAt
  rw [ZMod.val_natCast, (ZMod.natCast_eq_natCast_iff _ (x.val*k) _).mpr
    (((Nat.mod_modEq _ _).mul_right' _).of_dvd h.symm.dvd),
      Nat.cast_mul,ZMod.natCast_zmod_val,mul_comm,← nsmul_eq_mul,c.times]

lemma token_bound (hk : 0 < k) (h : L*k = R) {X : Finset F}
    (hb : ∀ T : F, (reps (X.image (fun z => z^k)) T).card ≤ B) :
    Bound (low L (c.part X)) (low L (c.part X)) B := by
  intro t
  apply le_trans _ (hb (c.token k t))
  apply card_le_card_of_injOn (c.token k) _ (c.token_inj hk h).injOn
  intro u hu
  obtain ⟨ha,hb⟩ := mem_meet.mp hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,hj'⟩ := mem_image.mp hb
  have he : t = sectionAt L (i+j) := by
    rw [section_add (show L ∣ R from ⟨k,h.symm⟩),hj',add_sub_cancel]
  apply mem_filter.mpr
  rw [he,c.token_val h,c.token_val h,c.add,mul_pow,mul_div_cancel_left₀ _
    (pow_ne_zero _ (c.nz _))]
  exact ⟨mem_image_of_mem _ (c.letter.mp hi),mem_image_of_mem _ (c.letter.mp hj)⟩

end Cyclic

end Erdos749.Coral
