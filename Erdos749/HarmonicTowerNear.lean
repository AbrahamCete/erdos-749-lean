import Erdos749.HarmonicTowerMargins

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.HarmonicTower

namespace Plan
variable (p : Plan) {i j : ℕ}

lemma slope (hi : i < p.m) (j : ℕ) :
    (p.label j).e*(2*p.m-(i+1)) + (p.build.layer i).R ≤ p.build.D := by
  have hh : (p.label j).e ≤ p.unit+3 := Nat.add_le_add_right (p.bound j).2 3
  have he : 2*p.m-(i+1)+(i+1) = 2*p.m := Nat.sub_add_cancel (by omega)
  have hu := p.width_floor
  rw [pay_top] at hu
  rw [combined,rate,ite_eq_right (Nat.succ_ne_zero i)]
  linarith only [hu,congrArg (p.unit*·) he,Nat.mul_le_mul_right (2*p.m-(i+1)) hh,
    Nat.sub_le (2*p.m) (i+1),show 0 ≤ p.K*p.m from Nat.zero_le _]

lemma excess (hi : i < p.m) :
    (p.build.layer i).R + (p.build.layer i).R ≤ p.build.D := by
  have hx : p.rate (i+1) ≤ p.rate p.m := p.monotone hi
  rw [combined]
  have := p.width_floor
  omega

lemma harmonic (hij : i < j) (hj : j ≤ p.m) :
    p.weight j + 2*(2*p.build.slack) + 2*(p.build.layer i).R ≤
      (p.build.layer i).c.h+(p.build.layer i).b+
        (2*p.m-(i+1))*cut p.m (8*p.K) j*p.g := by
  have ht := p.total i
  rw [Level.H,wide] at ht
  have hs := Nat.mul_le_mul_right p.g (deeper (8*p.K) (show i+1 ≤ j from hij) hj)
  rw [combined,weight]
  change 8*p.K*p.g*j+3+2*(2*(100*(p.m+1)))+_ ≤ _
  linarith only [ht,hs,p.base_le,show 0 ≤ i from Nat.zero_le _]

lemma near (hi : i < p.m) (hij : i < j) (hj : j ≤ p.m) :
    (p.label j).e*(p.weight j+2*(2*p.build.slack)+p.build.D+(p.build.layer i).R+p.build.D)+
        (p.build.layer i).R*(p.label j).h+p.build.D ≤
    (p.label j).e*((p.build.layer i).c.h+(p.build.layer i).b+(p.build.layer i).R)+
        p.build.D*(p.label j).h := by
  have hh : (p.label j).h = 2*(p.label j).e + (cut p.m (8*p.K) j+2)*p.g :=
    congrArg (2*(p.label j).e + ·) (ite_eq_right (by omega : ¬ j = 0))
  have hs := Nat.mul_le_mul_right (cut p.m (8*p.K) j*p.g) (p.slope hi j)
  have hw := Nat.mul_le_mul_left (p.label j).e (p.harmonic hij hj)
  have he := Nat.mul_le_mul_right p.g (p.excess hi)
  have hd := Nat.le_mul_of_pos_right p.build.D (by have := p.gpos; omega : 0 < p.g)
  rw [hh]
  linarith only [hs,hw,he,hd]

/-- Every m-layer schedule satisfying the elementary depth constraint
is valid with these clocks. -/
theorem valid (hc : 2^p.m ≤ p.g) : p.build.Valid where
  positive := by change 1 ≤ p.g; have := p.gpos; omega
  diagonal := hc
  tall := by change 1 ≤ p.rate p.m; have := p.big; have := p.floor p.m; omega
  size := p.size
  base_e := rfl
  base_b := by
    change 2*(p.floorRate+3)+(p.K*p.m+20) = p.wide 0
    simp [wide,rate,area]; ring
  many := fun i _ => p.enough i
  base_room := p.bottom_room
  base_pay := p.bottom_pay
  rate := fun i _ => p.combined i
  width := fun i _ => p.total i
  weight := fun _ _ _ hij _ => p.prices hij
  pay := fun i hi _ hij hj => ⟨p.space hi,p.pins i hj,p.far hi hj,p.near hi hij hj⟩

end Plan

end Erdos749.HarmonicTower
