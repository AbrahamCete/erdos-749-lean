import Erdos749.DeltaFrame

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Delta
open Orchard
open Trellis (mixed Bound meet mem_meet)
open Page (Covers)

variable {p n m q k d r i j N M : ℕ} [Fact p.Prime]

/-! The three conjugate linear forms give a coordinate system. -/

variable {x z : Sky p} {v u : V (Sky p)}
variable (F : Frame p n)

def V.home (v : V (Sky p)) (n : ℕ) :=
  v.x ∈ cell p n ∧ v.y ∈ cell p n ∧ v.z ∈ cell p n

def V.nonzero (v : V (Sky p)) := v.x ≠ 0 ∨ v.y ≠ 0 ∨ v.z ≠ 0

def Frame.b (F : Frame p n) := orbit p n F.a
def Frame.c (F : Frame p n) := orbit p n F.b

lemma Frame.ab : F.a ≠ F.b := F.fresh.symm

lemma Frame.ca : F.c ≠ F.a := by
  intro h
  have he : orbit p n F.c = F.a := turn3 F.hea
  rw [h] at he
  exact F.fresh he

lemma Frame.cb : F.c ≠ F.b := by
  intro h
  exact F.fresh ((orbit p n).injective h)

lemma Frame.a0 : F.a ≠ 0 := by
  intro h
  exact F.fresh (by rw [h,map_zero])

lemma Frame.safe_bc (i : Bool) : test p i (axis F.b F.c) ≠ 0 := by
  have hh := (map_ne_zero (orbit p n)).mpr (F.safe i)
  rwa [map_test,map_axis] at hh

lemma Frame.safe_ac (i : Bool) : test p i (axis F.a F.c) ≠ 0 := by
  have hh := (map_ne_zero (orbit p n)).mpr (F.safe_bc i)
  rw [map_test,map_axis,show orbit p n F.c = F.a from turn3 F.hea] at hh
  have he : axis F.a F.c = axis F.c F.a := by simp [axis,mul_comm,add_comm]
  rw [he]; exact hh

lemma V.home.fixed (h : v.home n) : v.map (orbit p n) = v :=
  V.ext (turn h.1) (turn h.2.1) (turn h.2.2)

lemma V.home.see (h : v.home n) (a : Sky p) :
    orbit p n (v.see a) = v.see (orbit p n a) := by
  rw [map_see,h.fixed]

lemma V.home.scale (h : v.home n) (hx : x ∈ cell p n) : (v.times x).home n :=
  ⟨(cell p _).mul_mem hx h.1,(cell p _).mul_mem hx h.2.1,(cell p _).mul_mem hx h.2.2⟩

lemma Frame.inj (hv : v.home n) (hu : u.home n) (he : v.see F.a = u.see F.a) : v = u := by
  have hb : v.see F.b = u.see F.b := by rw [Frame.b,← hv.see,← hu.see,he]
  have hc : v.see F.c = u.see F.c := by rw [Frame.c,← hv.see,← hu.see,hb]
  exact three he hb hc F.ab F.ca F.cb

lemma Frame.big (hv : v.home n) : v.see F.a ∈ cell p (3*n) := by
  obtain ⟨hx,hy,hz⟩ := hv
  apply (cell p _).add_mem
  · exact (cell p _).add_mem (grow hx) ((cell p _).mul_mem F.hea (grow hy))
  exact (cell p _).mul_mem ((cell p _).pow_mem F.hea 2) (grow hz)

lemma Frame.live (hv : v.home n) (hn : v.nonzero) : Live n (v.see F.a) := by
  have h0 : (V.mk (0 : Sky p) 0 0).home n := by simp [V.home]
  refine ⟨F.big hv,fun he => ?_⟩
  have hh := F.inj hv h0 (by rw [he]; simp [V.see])
  rw [hh] at hn
  simp [V.nonzero] at hn

lemma raw_home (hx : x ∈ cell p n) (ht : z ∈ cell p n) : (raw p x z).home n :=
  ⟨hx,(cell p _).pow_mem hx _,(cell p _).add_mem ((cell p _).pow_mem hx _) ht⟩

lemma raw_ne (hp : 0 < p) (h : x ≠ 0 ∨ z ≠ 0) : (raw p x z).nonzero := by
  by_cases hx : x = 0
  · simp [hx,raw,V.nonzero,zero_pow hp.ne',zero_pow (by positivity : p^2 ≠ 0),
      h.resolve_left (not_not.mpr hx)]
  exact Or.inl hx

lemma curve_home (i : Bool) (hx : x ∈ cell p n) : (curve p i x).home n := by
  cases i
  · exact ⟨one_mem _,hx,(cell p _).pow_mem hx _⟩
  exact raw_home hx (one_mem _)

lemma Frame.live_curve (i : Bool) (hx : x ∈ cell p n) : Live n ((curve p i x).see F.a) :=
  F.live (curve_home i hx) ((curve_pos (by have := F.hp; omega : 0 < p) i x).imp_right Or.inr)

end Erdos749.Delta
