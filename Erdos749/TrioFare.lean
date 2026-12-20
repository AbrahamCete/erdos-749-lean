import Erdos749.DuetLog

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trio

/-! Doubling bursts, with three lower-end views. A unit, five
units, and one unit are reserved on one, two, and three adjacent
clocks respectively. This budget uses *two* high-row savings. -/

structure Plan extends Duet.Cycle 0 where
  g : ℕ
  many : 2 ≤ g
  orders : 2^m ≤ 2*g
  large : 16384 ≤ 4*B*g
  slack : 7*d+22 ≤ 4*B*g

namespace Plan
variable (a : Plan) {t u v : ℕ}

def width := 7*a.d+16
def tip (t : ℕ) := a.B*a.spent t
def lead (t : ℕ) := a.width*t-7*a.tip t
def upper (v u : ℕ) :=
  if a.burst v = a.burst u then a.width*v else a.lead v
def lower (v u : ℕ) :=
  if a.burst v = a.burst u then a.tip u
  else if a.burst v = a.burst u+1 then 5*a.tip u
  else if a.burst v = a.burst u+2 then a.tip u else 0
def fare (v u : ℕ) := a.upper v u + a.lower v u

lemma quota (ht : a.total ≤ t) : a.lead t + 7*a.tip t = a.width*t := by
  have hh : a.tip t ≤ a.d*t := a.progress ht
  rw [lead,Nat.sub_add_cancel]
  unfold width
  rw [add_mul,mul_assoc]
  omega

lemma shift3 (h : a.burst u+3 ≤ a.burst v) :
    3*a.heft (a.burst u) ≤ a.work u v := by
  unfold Duet.Cycle.work
  rw [sum_eq_sum_Ico_succ_bot (by omega : a.burst u < a.burst v),
    sum_eq_sum_Ico_succ_bot (by omega : a.burst u+1 < a.burst v),sum_eq_sum_Ico_succ_bot h]
  have h₁ : a.heft (a.burst u) ≤ a.heft (a.burst u+1) := a.growing (by omega)
  have h₂ : a.heft (a.burst u) ≤ a.heft (a.burst u+2) := a.growing (by omega)
  omega

lemma traffic (h : u ≤ v) (hu : a.total ≤ u) :
    4*a.B*(∑ i ∈ a.region v u, a.level u i) + 16*v ≤ 8*a.B*(v-u) + a.fare v u := by
  have hh := Nat.mul_le_mul_left (4*a.B) (a.load_bound h hu)
  have he := congrArg (4*a.B * ·) (a.elapsed h hu)
  have hp := (a.paced (a.burst v)).trans (Nat.mul_le_mul_left _ (a.left (hu.trans h)))
  have ht := Nat.mul_le_mul_left a.B (a.budget hu)
  have hr := (a.progress hu).trans (Nat.mul_le_mul_left _ h)
  have hm := a.before h
  have hg := Nat.mul_le_mul_left a.B (a.growing hm)
  have hq := a.quota (hu.trans h)
  have hx := congrArg (4*a.B * ·) (Nat.sub_add_cancel h)
  have hy := Nat.zero_le (a.B*a.spent v)
  unfold tip width at hq
  unfold fare upper lower
  split_ifs with h₁ h₂ h₃
  · have hs : a.work u v = 0 := by simp [Duet.Cycle.work,h₁]
    rw [hs] at hh
    unfold width tip
    linarith only [hh,hp,hr,hx,Nat.mul_le_mul_left (4*a.B) h]
  · have hw := Nat.mul_le_mul_left a.B (a.shift1 h₂.ge)
    unfold tip
    linarith only [hh,he,hp,ht,hg,hq,hw,hx,hy]
  · have hw := Nat.mul_le_mul_left a.B (a.shift2 h₃.ge)
    unfold tip
    linarith only [hh,he,hp,ht,hg,hq,hw,hx,hy]
  · have hw := Nat.mul_le_mul_left a.B (a.shift3 (show a.burst u+3 ≤ a.burst v by omega))
    linarith only [hh,he,hp,ht,hg,hq,hw,hx,hy,Nat.zero_le (a.B*a.heft (a.burst u))]

end Plan

end Erdos749.Trio
