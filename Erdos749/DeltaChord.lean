import Erdos749.DeltaWeights

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Delta
open Orchard
open Trellis (mixed Bound meet mem_meet)
open Page (Covers)

variable {p n m q k d r i j N M : ℕ} [Fact p.Prime]

/-! A secant of maximum possible multiplicity. Interpolate the
first two conjugates of B² and normalize the error at the third. -/

variable {a b c s x y : Sky p}

structure Chord (p n : ℕ) [Fact p.Prime] where
  b : Sky p
  s : Sky p
  hb : b ∈ cell p n
  hs : s ∈ cell p n
  fresh : b^p ≠ b
  balance : s^(p^2)*((b^(p^2)-b)*(b^(p^2)-b^p)) = -1

lemma chord (p : ℕ) [Fact p.Prime] (hn : 3 ≤ n) : Nonempty (Chord p n) := by
  have hp := (Fact.out : p.Prime).one_lt
  have hh : ¬ pond p (by omega : 0 < n) ⊆ pond p (by decide : 0 < 2) := by
    intro hs
    have hc := card_le_card hs
    rw [pond_size,pond_size] at hc
    exact (Nat.pow_lt_pow_right hp (by omega : 2 < n)).not_ge hc
  obtain ⟨b,hb,hb'⟩ := not_subset.mp hh
  have he : b^(p^2) ≠ b := by
    intro he'
    apply hb'
    rwa [mem_pond,in_cell,orbit,iterateFrobenius_def]
  have hy : b^p ≠ b := by
    intro h
    exact he (by rw [sq,pow_mul,h,h])
  have hz : b^(p^2) ≠ b^p := by
    rw [sq,pow_mul]
    intro h
    apply hy
    apply (orbit p 1).injective
    simpa only [orbit,iterateFrobenius_def,pow_one] using h
  let R := (b^(p^2)-b)*(b^(p^2)-b^p)
  have hr : R ≠ 0 := mul_ne_zero (sub_ne_zero.mpr he) (sub_ne_zero.mpr hz)
  have hm := mem_pond.mp hb
  have hu : -1/R ∈ cell p n := (cell p _).div_mem ((cell p _).neg_mem (one_mem _))
    ((cell p _).mul_mem ((cell p _).sub_mem ((cell p _).pow_mem hm _) hm)
      ((cell p _).sub_mem ((cell p _).pow_mem hm _) ((cell p _).pow_mem hm _)))
  refine ⟨b,(-1/R)^(p^(n-2)),hm,(cell p _).pow_mem hu _,hy,?_⟩
  have ht := turn hu
  rw [orbit,iterateFrobenius_def] at ht
  rw [← pow_mul,← pow_add,Nat.sub_add_cancel (by omega : 2 ≤ n),ht]
  exact div_mul_cancel₀ _ hr

namespace Chord

variable (L : Chord p n) {t u v : Sky p}

lemma s0 : L.s ≠ 0 := by
  intro h
  have hg := L.balance
  have := (Fact.out : p.Prime).pos
  rw [h,zero_pow (by positivity : p^2 ≠ 0),zero_mul] at hg
  exact neg_ne_zero.mpr one_ne_zero hg.symm

lemma b0 : L.b ≠ 0 := by
  intro h
  exact L.fresh (by rw [h,zero_pow (Fact.out : p.Prime).pos.ne'])

abbrev Triple (p : ℕ) [Fact p.Prime] := Sky p × Sky p × Sky p

def chart (x : Triple p) : Ray p :=
  (L.s*(x.1+x.2.1*L.b+x.2.2*L.b^2),x.2.2)

def Small (x : Triple p) :=
  x.1 ∈ cell p 1 ∧ x.2.1 ∈ cell p 1 ∧ x.2.2 ∈ cell p 1

lemma zero {x : Triple p} (h : Small x) (he : L.chart x = (0,0)) : x = (0,0,0) := by
  obtain ⟨a,b,c⟩ := x
  obtain ⟨ha,hb,_⟩ := h
  obtain ⟨he,hc⟩ := Prod.mk.inj he
  change c = 0 at hc
  subst c
  simp only [zero_mul,add_zero] at he
  have ha' : a+b*L.b = 0 := (mul_eq_zero.mp he).resolve_left L.s0
  have hb' : a+b*L.b^p = 0 := by
    have hf := congrArg (orbit p 1) ha'
    rw [map_add,map_mul,map_zero,turn ha,turn hb,orbit,iterateFrobenius_def,pow_one] at hf
    exact hf
  have hc' : b*(L.b^p-L.b) = 0 := by linear_combination hb' - ha'
  have hb0 := (mul_eq_zero.mp hc').resolve_right (sub_ne_zero.mpr L.fresh)
  simp [hb0] at ha'
  exact Prod.ext ha' (Prod.ext hb0 rfl)

lemma inj {x y : Triple p} (hx : Small x) (hy : Small y) (he : L.chart x = L.chart y) :
    x = y := by
  have hh : Small (x-y) :=
    ⟨(cell p _).sub_mem hx.1 hy.1,(cell p _).sub_mem hx.2.1 hy.2.1,
      (cell p _).sub_mem hx.2.2 hy.2.2⟩
  apply sub_eq_zero.mp
  apply L.zero hh
  rw [show L.chart (x-y) = L.chart x-L.chart y by ext <;> simp [chart]; ring,he,sub_self]
  rfl

lemma apart {x : Triple p} (hx : Small x) (hz : x ≠ (0,0,0)) : Good (L.chart x) n := by
  have ha : x.1 ∈ cell p n := tiny_home hx.1
  have hb : x.2.1 ∈ cell p n := tiny_home hx.2.1
  have hc : x.2.2 ∈ cell p n := tiny_home hx.2.2
  refine ⟨(cell p _).mul_mem L.hs ((cell p _).add_mem ((cell p _).add_mem ha
    ((cell p _).mul_mem hb L.hb)) ((cell p _).mul_mem hc ((cell p _).pow_mem L.hb _))),
    hx.2.2,?_⟩
  by_contra! h
  exact hz (L.zero hx (Prod.ext h.1 h.2))

end Chord

end Erdos749.Delta
