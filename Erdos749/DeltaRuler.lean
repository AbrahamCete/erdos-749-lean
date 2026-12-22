import Erdos749.DeltaFibre

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Delta
open Orchard
open Trellis (mixed Bound meet mem_meet)
open Page (Covers)

variable {p n m q k d r i j N M : ℕ} [Fact p.Prime]

/-! The cheap arm is an inverse projective line, with ordered self
cap two. We only need linear and quadratic interpolation. -/

structure Line (p n : ℕ) [Fact p.Prime] where
  x : Sky p
  y : Sky p
  hx : x ∈ cell p n
  hy : y ∈ cell p n
  ok : x ≠ 0 ∨ y ≠ 0

variable (F : Frame p n) (W : Wheel p n) (a b c d : Line p n)

def Line.val (a : Line p n) (F : Frame p n) := a.x+F.a*a.y

def Line.label (a : Line p n) (F : Frame p n) (W : Wheel p n) := - W.name (a.val F)

lemma Line.live : Live n (a.val F) := by
  let v : V (Sky p) := ⟨a.x,a.y,0⟩
  have hh : v.home n := ⟨a.hx,a.hy,zero_mem _⟩
  have hn : v.nonzero := a.ok.imp_right Or.inl
  simpa [v,V.see,Line.val] using F.live hh hn

lemma Line.same (h : a.x*b.y = a.y*b.x) : a.label F W = b.label F W := by
  have hr {u v : Sky p} (hu : u ∈ cell p n) (hv : v ∈ cell p n)
      (hz : v ≠ 0) (he : a.val F * v = u * b.val F) : a.label F W = b.label F W := by
    unfold Line.label
    apply congrArg Neg.neg
    apply (W.scalars (a.live F) (b.live F)).mpr
    rw [(div_eq_div_iff (b.live F).2 hz).mpr he]
    exact (cell p _).div_mem hu hv
  obtain hb | hb := b.ok
  · apply hr a.hx b.hx hb
    unfold Line.val; linear_combination -F.a*h
  apply hr a.hy b.hy hb
  unfold Line.val; linear_combination h

def Line.quad (a b : Line p n) : V (Sky p) :=
  ⟨a.x*b.x,a.x*b.y+a.y*b.x,a.y*b.y⟩

lemma Line.quad_home : (a.quad b).home n :=
  ⟨(cell p _).mul_mem a.hx b.hx,(cell p _).add_mem ((cell p _).mul_mem a.hx b.hy)
    ((cell p _).mul_mem a.hy b.hx),(cell p _).mul_mem a.hy b.hy⟩

lemma Line.quad_val : (a.quad b).see F.a = a.val F * b.val F := by
  simp only [Line.quad,V.see,Line.val]; ring

lemma Line.matching (h : a.label F W + b.label F W = c.label F W + d.label F W) :
    a.label F W = c.label F W ∨ a.label F W = d.label F W := by
  have hx := (a.live F).mul (b.live F)
  have hy := (c.live F).mul (d.live F)
  let r := (a.val F*b.val F)/(c.val F*d.val F)
  have hr : r ∈ cell p n := (W.scalars hx hy).mp (by
    simp only [Line.label,← neg_add,neg_inj] at h
    rw [W.product (a.live F) (b.live F),W.product (c.live F) (d.live F),h])
  have he : a.quad b = (c.quad d).times r := F.inj (a.quad_home b)
    ((c.quad_home d).scale hr) (by
      rw [see_scale,a.quad_val,c.quad_val]
      exact (div_mul_cancel₀ _ hy.2).symm)
  have hn : r ≠ 0 := div_ne_zero hx.2 hy.2
  have hh : (a.x*c.y-a.y*c.x)*(a.x*d.y-a.y*d.x) = 0 := by
    have hu := congrArg V.x he
    have hv := congrArg V.y he
    have hw := congrArg V.z he
    simp only [Line.quad,V.times] at hu hv hw
    apply mul_left_cancel₀ hn
    linear_combination -a.y^2 * hu + a.x*a.y * hv - a.x^2 * hw
  exact (mul_eq_zero.mp hh).imp (fun h => a.same F W c (sub_eq_zero.mp h))
    (fun h => a.same F W d (sub_eq_zero.mp h))

end Erdos749.Delta
