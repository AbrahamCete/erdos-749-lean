import Erdos749.SpliceCut

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Splice
open Trellis Harbor

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}

lemma bot_join (h : u+v = m) (x : Word u) (y : Word v) :
    bot u (join m x y) = x := by
  rw [join, bot_cast (by omega), Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_mul,
    CharP.cast_eq_zero (Word u) (4^u), zero_mul, add_zero]

lemma top_join (h : u+v = m) (x : Word u) (y : Word v) :
    top u v (join m x y) = y := by
  rw [join, top_cast h.le, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (ZMod.val_lt x), zero_add, ZMod.natCast_zmod_val]

lemma join_split (h : u+v = m) (x : Word m) :
    join m (bot u x) (top u v x) = x := by
  have ht : x.val / 4^u < 4^v := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← pow_add, h]
    exact x.val_lt
  rw [join, bot, top, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ht,
    Nat.mod_add_div, ZMod.natCast_zmod_val]

lemma word_ext {X Y : Word m} (h : u+v = m) (hx : bot u X = bot u Y)
    (hy : top u v X = top u v Y) : X = Y := by
  exact (join_split h X).symm.trans ((congrArg₂ (join m) hx hy).trans (join_split h Y))

lemma cut_join (ha : a ≤ b) (hb : b ≤ c) (x : ℕ) :
    join (c-a) (cut a b x) (cut b c x) = cut a c x := by
  rw [← bottom hb, ← upper ha hb, join_split (by omega)]

lemma cut_ext (ha : a ≤ b) (hb : b ≤ c) (hx : cut a b x = cut a b y)
    (hy : cut b c x = cut b c y) : cut a c x = cut a c y := by
  rw [← cut_join ha hb, hx, hy, cut_join ha hb]

lemma cast_ext (h : a ≤ b) (hx : (x:Word a) = (y:Word a))
    (hy : cut a b x = cut a b y) : (x:Word b) = (y:Word b) := by
  rw [← cut_zero b x, ← cut_zero b y]
  exact cut_ext (Nat.zero_le a) h (by simpa only [cut_zero] using hx) hy

def pair (h : u+v = m) : Word u × Word v ≃ Word m where
  toFun p := join m p.1 p.2
  invFun x := (bot u x, top u v x)
  left_inv p := Prod.ext (bot_join h p.1 p.2) (top_join h p.1 p.2)
  right_inv := join_split h

def tensor (m : ℕ) (s : Finset (Word u)) (t : Finset (Word v)) : Finset (Word m) :=
  (s ×ˢ t).image fun p => join m p.1 p.2

lemma tensor_size (h : u+v = m) (s : Finset (Word u)) (t : Finset (Word v)) :
    (tensor m s t).card = s.card * t.card := by
  change ((s ×ˢ t).image (pair h)).card = _
  rw [card_image_of_injective _ (pair h).injective, card_product]

lemma tensor_mem (h : u+v = m) {s : Finset (Word u)} {t : Finset (Word v)}
    {x : Word m} :
    x ∈ tensor m s t ↔ bot u x ∈ s ∧ top u v x ∈ t := by
  constructor
  · intro hx
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hx
    rw [bot_join h, top_join h]
    exact mem_product.mp hp
  · intro hx
    exact mem_image.mpr ⟨(bot u x, top u v x),mem_product.mpr hx,join_split h _⟩

lemma cut_tensor (ha : a ≤ b) (hb : b ≤ c)
    {s : Finset (Word (b-a))} {t : Finset (Word (c-b))} :
    cut a c x ∈ tensor (c-a) s t ↔ cut a b x ∈ s ∧ cut b c x ∈ t := by
  rw [tensor_mem (by omega), bottom hb, upper ha hb]

end Erdos749.Splice
