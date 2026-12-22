import Erdos749.DeltaPlane

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Delta
open Orchard
open Trellis (mixed Bound meet mem_meet)
open Page (Covers)

variable {p n m q k d r i j N M : ℕ} [Fact p.Prime]

/-! Inverting a projective point amounts to interchanging the three
pairs of conjugate factors. Work polynomially, without division in the
parameter: this also makes the value at a zero of one factor visible. -/

variable {R S : Type} [CommRing R] [CommRing S]

def blend (a b c x y z : R) : V R :=
  ⟨x*(b*c)+y*(c*a)+z*(a*b),
    x*(-(b+c))+y*(-(c+a))+z*(-(a+b)),x+y+z⟩

lemma blend_lone (a b c x : R) :
    blend a b c x 0 0 = (axis b c).times x := by simp [blend,axis,V.times]

lemma blend_rotate (a b c x y z : R) : blend a b c x y z = blend b c a y z x := by
  ext <;> simp only [blend] <;> ring

lemma blend_at (a b c x y z : R) :
    (blend a b c x y z).see a = x*((a-b)*(a-c)) := by
  simp only [V.see,blend]; ring

lemma map_blend (f : R →+* S) (a b c x y z : R) :
    (blend a b c x y z).map f = blend (f a) (f b) (f c) (f x) (f y) (f z) := by
  simp [blend,V.map]

def cross (a b c x y z : R) (u : V R) : V R :=
  blend a b c (x*(u.see b*u.see c)) (y*(u.see c*u.see a)) (z*(u.see a*u.see b))

lemma map_cross (f : R →+* S) (a b c x y z : R) (u : V R) :
    (cross a b c x y z u).map f =
      cross (f a) (f b) (f c) (f x) (f y) (f z) (u.map f) := by
  simp only [cross,map_blend,map_mul,map_see]

lemma cross_rotate (a b c x y z : R) (u : V R) :
    cross a b c x y z u = cross b c a y z x u := blend_rotate ..

section Field
variable {K : Type} [Field K] {a b c x y z : K} {u v : V K}

def reflect (a b c x y z : K) (u : V K) :=
  cross a b c (x/((a-b)*(a-c))) (y/((b-c)*(b-a))) (z/((c-a)*(c-b))) u

lemma reflect_at (hab : a ≠ b) (hac : a ≠ c) (x y z : K) (u : V K) :
    (reflect a b c x y z u).see a = x*(u.see b*u.see c) := by
  rw [reflect,cross,blend_at,mul_right_comm,div_mul_cancel₀ _ (mul_ne_zero
    (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac))]

lemma reflect_rotate (a b c x y z : K) (u : V K) :
    reflect a b c x y z u = reflect b c a y z x u := cross_rotate ..

lemma reflect_value (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (hx : x = u.see a * v.see a) (hy : y = u.see b * v.see b)
    (hz : z = u.see c * v.see c) :
    reflect a b c x y z u = v.times (u.see a * u.see b * u.see c) := by
  apply three _ _ _ hab hca hcb
  · rw [reflect_at hab hca.symm,see_scale,hx]; ring
  · rw [reflect_rotate,reflect_at hcb.symm hab.symm,see_scale,hy]; ring
  rw [reflect_rotate,reflect_rotate,reflect_at hca hcb,see_scale,hz]; ring

lemma reflect_base (hu : u.see a = 0) :
    reflect a b c x y z u =
      (axis b c).times (x/((a-b)*(a-c))*(u.see b*u.see c)) := by
  simp only [reflect,cross,hu,zero_mul,mul_zero,blend_lone]

end Field

variable {u v : V (Sky p)} {x y w : Sky p} (F : Frame p n)

def Frame.inverse (w : Sky p) (u : V (Sky p)) :=
  reflect F.a F.b F.c w (orbit p n w) (orbit p n (orbit p n w)) u

lemma Frame.inverse_test (hu : u.home n) (hv : v.home n)
    (h : w = u.see F.a * v.see F.a) (i : Bool) (ht : test p i v = 0) :
    test p i (F.inverse w u) = 0 := by
  have he : orbit p n w = u.see F.b * v.see F.b := by
    rw [h,map_mul,hu.see,hv.see]; rfl
  have he' : orbit p n (orbit p n w) = u.see F.c * v.see F.c := by
    rw [he,map_mul,hu.see,hv.see]; rfl
  rw [Frame.inverse,reflect_value F.ab F.ca F.cb h he he',
    scale_test (Fact.out : p.Prime).pos,ht,mul_zero]

lemma Frame.inverse_nonzero (hw : w ≠ 0) (i j : Bool) (x : Sky p)
    (hx : (curve p j x).see F.a = 0) :
    test p i (F.inverse w (curve p j x)) ≠ 0 := by
  have hp := (Fact.out : p.Prime).pos
  have hb := away hp j (F.safe j) F.ab x hx
  have hc := away hp j (F.safe_ac j) F.ca.symm x hx
  rw [Frame.inverse,reflect_base hx,scale_test hp]
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (div_ne_zero hw (mul_ne_zero
    (sub_ne_zero.mpr F.ab) (sub_ne_zero.mpr F.ca.symm))) (mul_ne_zero hb hc))) (F.safe_bc i)

end Erdos749.Delta
