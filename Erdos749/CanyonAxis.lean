import Erdos749.ReefWeather
import Erdos749.BeaconBridge

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Canyon
open Trellis Reef
open Real (exp log)


variable {a b c d h i j k l m n p r s t u v w B D E K L P Q R M N : ℕ}

/-! A triangular, mixed-radix turn. The amount of each turn can
depend on the **whole** previous word, not just the preceding digit. -/

variable [NeZero P] [NeZero R]

def low (P R : ℕ) [NeZero P] [NeZero R] (z : ZMod (P*R)) : ZMod P := z.val
def high (P R : ℕ) [NeZero P] [NeZero R] (z : ZMod (P*R)) : ZMod R := ↑(z.val/P : ℕ)

def encode (z : ZMod P × ZMod R) : ZMod (P*R) := ↑(z.1.val + P*z.2.val)

lemma encode_size (z : ZMod P × ZMod R) : z.1.val + P*z.2.val < P*R := by
  have h := Nat.mul_le_mul_left P (show z.2.val+1 ≤ R from z.2.val_lt)
  rw [Nat.mul_succ] at h
  have := z.1.val_lt
  omega

lemma encode_val (z : ZMod P × ZMod R) : (encode z).val = z.1.val + P*z.2.val :=
  ZMod.val_natCast_of_lt (encode_size z)

lemma bottom (z : ZMod (P*R)) : low P R z = ZMod.castHom (dvd_mul_right P R) (ZMod P) z := by
  unfold low
  rw [← map_natCast (ZMod.castHom (dvd_mul_right P R) (ZMod P)),ZMod.natCast_zmod_val]

@[simp] lemma low_back (x y : ℕ) :
    low P R ((x : ZMod (P*R))-y) = (x : ZMod P)-y := by
  rw [bottom,map_sub,map_natCast,map_natCast]

@[simp] lemma low_encode (z : ZMod P × ZMod R) : low P R (encode z) = z.1 := by
  simp [low,encode_val]

@[simp] lemma high_encode (z : ZMod P × ZMod R) : high P R (encode z) = z.2 := by
  change (((encode z).val / P : ℕ) : ZMod R) = z.2
  rw [encode_val,Nat.add_mul_div_left _ _ (NeZero.pos P),
    Nat.div_eq_of_lt z.1.val_lt,zero_add,ZMod.natCast_zmod_val]

lemma encode_injective : Function.Injective (encode (P:=P) (R:=R)) :=
  fun _ _ he => Prod.ext (by simpa using congrArg (low P R) he)
    (by simpa using congrArg (high P R) he)

@[simp] lemma encode_split (z : ZMod (P*R)) : encode (low P R z,high P R z) = z := by
  have h : z.val/P < R := (Nat.div_lt_iff_lt_mul (NeZero.pos P)).mpr
    (z.val_lt.trans_eq (mul_comm ..))
  change (↑((z.val : ZMod P).val + P * ((z.val/P : ℕ) : ZMod R).val) : ZMod (P*R)) = z
  rw [ZMod.val_natCast,ZMod.val_natCast_of_lt h,Nat.mod_add_div,ZMod.natCast_zmod_val]

def wheel (X : Finset (ZMod P)) (Y : Finset (ZMod R)) (w : ZMod P → ZMod R) :=
  (attachRows X Y w).image encode

lemma wheel_size (X : Finset (ZMod P)) (Y : Finset (ZMod R)) (w : ZMod P → ZMod R) :
    (wheel X Y w).card = X.card * Y.card := by
  rw [wheel,card_image_of_injective _ encode_injective,rows_card]

lemma in_wheel {X : Finset (ZMod P)} {Y : Finset (ZMod R)} {w : ZMod P → ZMod R}
    {z : ZMod (P*R)} :
    z ∈ wheel X Y w ↔ (low P R z,high P R z) ∈ attachRows X Y w := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    simpa using hx
  exact fun h => mem_image.mpr ⟨_,h,encode_split z⟩

end Erdos749.Canyon
