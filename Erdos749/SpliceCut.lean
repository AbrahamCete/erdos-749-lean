import Erdos749.HarborQuotaLimit

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Splice
open Trellis Harbor

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}

def cut (a b x : ℕ) : Word (b-a) := ((x / 4^a : ℕ) : Word (b-a))

def bot (u : ℕ) (x : Word m) : Word u := (x.val : Word u)
def top (u v : ℕ) (x : Word m) : Word v := ((x.val / 4^u : ℕ) : Word v)

def join (m : ℕ) (x : Word u) (y : Word v) : Word m :=
  ((x.val + 4^u*y.val : ℕ) : Word m)

@[simp] lemma cut_zero (b x : ℕ) : cut 0 b x = (x : Word b) := by simp [cut]

lemma cast_down (h : u ≤ m) (hxy : (x:Word m) = (y:Word m)) :
    (x:Word u) = (y:Word u) :=
  (ZMod.natCast_eq_natCast_iff ..).mpr
    (Nat.ModEq.of_dvd (pow_dvd_pow _ h) ((ZMod.natCast_eq_natCast_iff ..).mp hxy))

lemma cast_top (h : u+v ≤ m) (hxy : (x:Word m) = (y:Word m)) :
    ((x/4^u : ℕ) : Word v) = ((y/4^u : ℕ) : Word v) := by
  have he := (ZMod.natCast_eq_natCast_iff' ..).mp (cast_down h hxy)
  rw [add_comm, pow_add] at he
  rw [ZMod.natCast_eq_natCast_iff', ← Nat.mod_mul_left_div_self,
    ← Nat.mod_mul_left_div_self y, he]

lemma bot_cast (hu : u ≤ m) (x : ℕ) : bot u (x:Word m) = (x:Word u) :=
  cast_down hu (ZMod.natCast_zmod_val _)

lemma top_cast (hu : u+v ≤ m) (x : ℕ) :
    top u v (x:Word m) = ((x/4^u : ℕ) : Word v) :=
  cast_top hu (ZMod.natCast_zmod_val _)

lemma bottom (hb : b ≤ c) (x : ℕ) :
    bot (b-a) (cut a c x) = cut a b x :=
  bot_cast (Nat.sub_le_sub_right hb _) _

lemma upper (ha : a ≤ b) (hb : b ≤ c) (x : ℕ) :
    top (b-a) (c-b) (cut a c x) = cut b c x := by
  rw [cut, top_cast (by omega), Nat.div_div_eq_div_mul, ← pow_add,
    Nat.add_sub_of_le ha]
  rfl

lemma subcut (ha : a ≤ b) (hb : b ≤ c) (hc : c ≤ d) (he : cut a d x = cut a d y) :
    cut b c x = cut b c y := by
  rw [← upper ha hb, ← upper ha hb, ← bottom hc, he, bottom hc]

lemma prefix_cut (hb : b ≤ c) (he : (x:Word c) = (y:Word c)) :
    cut a b x = cut a b y := by
  by_cases ha : a ≤ b
  · exact cast_top (by omega : a+(b-a) ≤ c) he
  have hr : 4^(b-a) = 1 := by rw [Nat.sub_eq_zero_of_le (le_of_not_ge ha), pow_zero]
  unfold cut
  rw [ZMod.natCast_eq_natCast_iff', hr, Nat.mod_one, Nat.mod_one]

lemma cut_val (hb : b ≤ c) (x : ℕ) : cut a b (x:Word c).val = cut a b x :=
  prefix_cut hb (ZMod.natCast_zmod_val _)

lemma cut_add (a b x y : ℕ) :
    ∃ e : ℕ, e < 2 ∧ cut a b (x+y) = cut a b x + cut a b y + e := by
  unfold cut
  rw [Nat.add_div (by positivity), Nat.cast_add, Nat.cast_add]
  refine ⟨_,?_,rfl⟩
  split <;> decide

lemma cut_sum (h : b ≤ n) (he : (x:Word n) + y = z) (a : ℕ) :
    ∃ e : ℕ, e < 2 ∧ cut a b x + cut a b y + e = cut a b z := by
  obtain ⟨e,he',hh⟩ := cut_add a b x y
  exact ⟨e,he',hh.symm.trans (prefix_cut h (by rwa [Nat.cast_add]))⟩

end Erdos749.Splice
