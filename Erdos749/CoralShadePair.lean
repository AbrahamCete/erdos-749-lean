import Erdos749.CoralCyclic

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B C D L R M N : ℕ}

abbrev Room (R : ℕ) := ZMod R × ZMod R

def flip (b : Bool) (x : ZMod R) := if b then -x else x

lemma flip_flip (b : Bool) (x : ZMod R) : flip b (flip b x) = x := by cases b <;> simp [flip]

lemma flip_add (b : Bool) (x y : ZMod R) : flip b (x+y) = flip b x + flip b y := by
  cases b <;> simp [flip,add_comm]

lemma flip_neg (b : Bool) (x : ZMod R) : flip b (-x) = -flip b x := by
  cases b <;> simp [flip]

lemma flip_inj (b : Bool) : Function.Injective (flip (R := R) b) :=
  Function.LeftInverse.injective (flip_flip b)

def hue (h : 2 ∣ R) := ZMod.castHom h (ZMod 2)

lemma hue_flip (h : 2 ∣ R) (b : Bool) (x : ZMod R) : hue h (flip b x) = hue h x := by
  cases b <;> simp [flip]

def tint (b : Bool) : ZMod 2 := if b then 1 else 0

def color (h : 2 ∣ R) (x : Room R) := hue h x.1 + hue h x.2

lemma color_neg (h : 2 ∣ R) (x : Room R) : color h (-x) = color h x := by
  simp [color]

lemma clash {h : 2 ∣ R} {x y : Room R} {i j : Bool}
    (hx : color h x = tint i) (hy : color h y = tint j) (hi : i ≠ j) : x+y ≠ 0 := by
  intro he
  rw [eq_neg_of_add_eq_zero_right he,color_neg,hx] at hy
  cases i <;> cases j <;> simp_all [tint]

namespace Cyclic
variable [NeZero R] (c : Cyclic m R) (h : 2 ∣ R)

def cut (a b : Bool) : Finset (Room R) :=
  univ.filter (fun x => c.w (flip a x.1) + c.w (flip b x.2) = 1 ∧ color h x = tint b)

lemma mem_cut {a b : Bool} {x : Room R} : x ∈ c.cut h a b ↔
    c.w (flip a x.1) + c.w (flip b x.2) = 1 ∧ color h x = tint b := by
  simp [cut]

lemma cut_inj (a b : Bool) :
    Set.InjOn (fun x => c.w (flip a x.1)) (↑(c.cut h a b) : Set (Room R)) := by
  intro x hx y hy he
  have hh := (c.mem_cut h).mp hx |>.1
  dsimp only at he
  rw [he] at hh
  exact Prod.ext (flip_inj a (c.inj he))
    (flip_inj b (c.inj (add_left_cancel (hh.trans ((c.mem_cut h).mp hy).1.symm))))

end Cyclic

end Erdos749.Coral
