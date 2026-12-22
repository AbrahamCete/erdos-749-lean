import Erdos749.DeltaCircle

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Delta
open Orchard
open Trellis (mixed Bound meet mem_meet)
open Page (Covers)

variable {p n m q k d r i j N M : ℕ}

/-! The two rational curves containing the points of the blocking set.
All three coordinates are kept homogeneous when we invert a point. -/

@[ext] structure V (R : Type) where
  x : R
  y : R
  z : R

variable {R : Type} [CommRing R]

def V.times (v : V R) (c : R) : V R := ⟨c*v.x,c*v.y,c*v.z⟩

def V.see (v : V R) (a : R) := v.x+a*v.y+a^2*v.z

def axis (a b : R) : V R := ⟨a*b,-(a+b),1⟩

def raw (p : ℕ) (u t : R) : V R := ⟨u,u^p,u^(p^2)+t⟩

def curve (p : ℕ) (b : Bool) (u : R) : V R :=
  if b then raw p u 1 else ⟨1,u,u^(p+1)⟩

def bend (p : ℕ) (v : V R) := v.x^p*v.z-v.y^(p+1)

def test (p : ℕ) (b : Bool) (v : V R) :=
  if b then v.y * bend p v ^ (p-1) - v.x^(p^2) else bend p v

def deg (p : ℕ) (b : Bool) := if b then p^2 else p+1

lemma see_scale (v : V R) (c a : R) : (v.times c).see a = c*v.see a := by
  simp only [V.times,V.see]; ring

lemma see_axis (a b c : R) : (axis a b).see c = (c-a)*(c-b) := by
  simp only [axis,V.see]; ring

lemma scale_bend (p : ℕ) (v : V R) (c : R) :
    bend p (v.times c) = c^(p+1)*bend p v := by
  simp only [bend,V.times,mul_pow,pow_succ]; ring

lemma scale_test (hp : 0 < p) (b : Bool) (v : V R) (c : R) :
    test p b (v.times c) = c^deg p b * test p b v := by
  cases b
  · exact scale_bend _ _ _
  have he : (p+1)*(p-1)+1 = p^2 := by
    rw [Nat.mul_sub,mul_one]
    have : (p+1)*p = p^2+p := by ring
    have : p^2 ≥ 1 := by nlinarith
    omega
  have hh : c*(c^(p+1))^(p-1) = c^(p^2) := by rw [← pow_mul,← pow_succ',he]
  simp only [test,deg,ite_true,scale_bend,mul_pow]
  simp only [V.times]
  linear_combination v.y * (bend p v ^ (p - 1)) * hh

lemma test_curve (hp : 0 < p) (b : Bool) (u : R) :
    test p b (curve p b u) = 0 := by
  cases b
  · simp [test,curve,bend]
  have he : bend p (raw p u 1) = u^p := by
    have hh : (u^p)^(p+1) = u^(p^2) * u^p := by rw [pow_succ,← pow_mul,sq]
    simp only [bend,raw,hh]; ring
  have hh : u^p * (u^p)^(p-1) = u^(p^2) := by
    rw [← pow_succ',Nat.sub_add_cancel hp,← pow_mul,sq]
  simp only [test,curve,ite_true,he,sub_eq_zero]
  exact hh

lemma curve_pos (hp : 0 < p) (b : Bool) (u : R) [Nontrivial R] :
    (curve p b u).x ≠ 0 ∨ (curve p b u).z ≠ 0 := by
  cases b
  · simp [curve]
  by_cases hu : u = 0
  · simp [curve,raw,hu,zero_pow (by positivity : p^2 ≠ 0)]
  exact Or.inl hu

section Field
variable {F : Type} [Field F] {v w : V F} {a b c : F}

lemma two_zero (ha : v.see a = 0) (hb : v.see b = 0) (hne : a ≠ b) :
    v = (axis a b).times v.z := by
  unfold V.see at ha hb
  have hy : v.y = v.z * -(a+b) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination ha - hb
  have hx : v.x = v.z * (a*b) := by linear_combination ha - a*hy
  exact V.ext hx hy (mul_one _).symm

lemma three_zero (ha : v.see a = 0) (hb : v.see b = 0) (hc : v.see c = 0)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) : v.x = 0 ∧ v.y = 0 ∧ v.z = 0 := by
  have he := two_zero ha hb hab
  rw [he,see_scale,see_axis] at hc
  have hz : v.z = 0 := (mul_eq_zero.mp hc).resolve_right
    (mul_ne_zero (sub_ne_zero.mpr hca) (sub_ne_zero.mpr hcb))
  rw [he,hz]
  simp [V.times]

lemma three (ha : v.see a = w.see a) (hb : v.see b = w.see b) (hc : v.see c = w.see c)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) : v = w := by
  let u := V.mk (v.x-w.x) (v.y-w.y) (v.z-w.z)
  have he (t : F) (ht : v.see t = w.see t) : u.see t = 0 := by
    unfold V.see at ht
    dsimp only [u,V.see]; linear_combination ht
  obtain ⟨hx,hy,hz⟩ := three_zero (he a ha) (he b hb) (he c hc) hab hca hcb
  exact V.ext (sub_eq_zero.mp hx) (sub_eq_zero.mp hy) (sub_eq_zero.mp hz)

lemma away (hp : 0 < p) (j : Bool) (ha : test p j (axis a b) ≠ 0)
    (hab : a ≠ b) (u : F) (hs : (curve p j u).see a = 0) :
    (curve p j u).see b ≠ 0 := by
  intro ht
  have he := two_zero hs ht hab
  have hz : (curve p j u).z ≠ 0 := by
    intro hz
    obtain hr | hr := curve_pos hp j u
    · exact hr (by rw [he,hz]; simp [V.times])
    exact hr hz
  have hh := test_curve hp j u
  rw [he,scale_test hp] at hh
  exact (mul_ne_zero (pow_ne_zero _ hz) ha) hh

end Field

end Erdos749.Delta
