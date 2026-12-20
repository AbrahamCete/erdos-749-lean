import Erdos749.HarmonicTowerPlan

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.HarmonicTower

namespace Plan
variable (p : Plan) {i j : ℕ}

lemma width_floor : 2*p.rate p.m+p.K*p.m+8*p.m+26 ≤ p.build.D := by
  change _ ≤ p.wide p.m
  unfold wide
  omega

lemma width_extra : 8*p.floorRate ≤ p.build.D := by
  have hh := p.width_floor
  rw [pay_top] at hh
  have := Nat.le_mul_of_pos_right p.unit p.depth
  have := p.spread
  omega

lemma bottom_room : (p.label 0).e+13 ≤ p.build.D := by
  change p.floorRate+3+13 ≤ p.build.D
  have := p.width_extra
  have := p.big
  omega

lemma bottom_pay :
    (p.label 0).e*(2*(p.label 0).e+p.build.D+p.build.D)+
      ((p.label 0).e+13)*(p.label 0).h+p.build.D ≤
    (p.label 0).e*((p.label 0).h+((p.label 0).e+13))+p.build.D*(p.label 0).h := by
  have hf : p.floorRate^2 ≤ p.build.D*(p.K*p.m) := by
    have hh : 2*p.rate p.m ≤ p.build.D := by have := p.width_floor; omega
    apply le_trans _ (Nat.mul_le_mul_right _ hh)
    rw [floorRate,pay_top,unit]
    exact le_of_eq (by ring)
  have he : (p.label 0).e = p.floorRate+3 := rfl
  have hh : (p.label 0).h = 2*(p.floorRate+3)+(p.K*p.m+20) := rfl
  rw [he,hh]
  linarith only [hf,p.floor_le,p.width_extra,p.big]

lemma space {i : ℕ} (hi : i < p.m) :
    (p.build.layer i).R + 2*p.build.slack ≤ p.build.D := by
  rw [combined]
  change p.rate (i+1)+3+2*(100*(p.m+1)) ≤ p.build.D
  have hx : p.rate (i+1) ≤ p.rate p.m := p.monotone hi
  have := p.width_floor
  have := p.base_le
  omega

lemma fee (hj : j ≤ p.m) : p.weight j ≤ 2*p.floorRate+3 := by
  unfold weight floorRate
  linarith only [Nat.mul_le_mul_left (8*p.K*p.g) hj]

lemma pins (i) (hj : j ≤ p.m) :
    p.weight j+2*(2*p.build.slack)+2*(p.build.layer i).r ≤ 2*(p.build.layer i).b := by
  change p.weight j+2*(2*(100*(p.m+1)))+2*p.rate i ≤ 2*p.wide i
  have := p.fee hj
  have := p.floor i
  have := p.base_le
  unfold wide
  omega

lemma far (hi : i < p.m) (hj : j ≤ p.m) :
    p.weight j+2*(2*p.build.slack)+2*(p.build.layer i).R+(p.build.layer i).c.e ≤
      p.build.D+(p.build.layer i).c.h := by
  rw [combined]
  change p.weight j+2*(2*(100*(p.m+1)))+2*(p.rate (i+1)+3)+(p.inc (i+1)+3) ≤
    p.build.D+(2*(p.inc (i+1)+3)+p.surplus (i+1))
  have hs : 3*p.floorRate ≤ p.inc (i+1) := by
    unfold inc
    have := p.spread
    simp only [Nat.succ_ne_zero,↓reduceIte]
    split <;> simp only [mul_zero,mul_one] <;> omega
  have hx : p.rate (i+1) ≤ p.rate p.m := p.monotone hi
  have := p.width_floor
  have := p.base_le
  have := p.fee hj
  omega

end Plan

end Erdos749.HarmonicTower
