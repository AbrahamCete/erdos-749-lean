import Erdos749.HarmonicTowerSteps

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.HarmonicTower

/-! The first step has a short innermost clock of rate 4Kmg; all
subsequent entropies are equal multiples of 8Kg². The asymmetry at
the bottom pays for double-hit removal and the far-range pins. -/

structure Plan where
  m : ℕ
  g : ℕ
  K : ℕ
  depth : 1 ≤ m
  cap : 2*m ≤ g
  room : 1000*(m+1) ≤ K

namespace Plan
variable (p : Plan)

def unit := 8*p.K*p.g^2
def floorRate := 4*p.K*p.m*p.g
def rate (i : ℕ) := if i = 0 then p.floorRate else p.unit*i
def surplus (i : ℕ) :=
  if i = 0 then p.K*p.m+20 else (cut p.m (8*p.K) i+2)*p.g
def inc (i : ℕ) := if i = 0 then p.floorRate else p.unit-p.floorRate
    *(if i = 1 then 1 else 0)
def wide (i : ℕ) :=
  2*p.rate i+area p.m (8*p.K) i*p.g+p.K*p.m+20+8*i+6
def weight (i : ℕ) := 8*p.K*p.g*i+3

lemma gpos : 2 ≤ p.g := by have := p.depth; have := p.cap; omega

lemma base_le : 1000*(p.m+1) ≤ p.K*p.m :=
  p.room.trans (Nat.le_mul_of_pos_right _ p.depth)

lemma floor_le : 4*(p.K*p.m) ≤ p.floorRate := by
  rw [floorRate,← mul_assoc]
  exact Nat.le_mul_of_pos_right _ (by have := p.gpos; omega)

lemma spread : 4*p.floorRate ≤ p.unit := by
  unfold unit floorRate
  linarith only [Nat.mul_le_mul_left (8*p.K*p.g) p.cap]

lemma big : 4000 ≤ p.floorRate := by
  have := p.base_le; have := p.floor_le; omega

lemma bound (i : ℕ) : p.floorRate ≤ p.inc i ∧ p.inc i ≤ p.unit := by
  have := p.spread
  unfold inc
  split_ifs <;> simp <;> omega

lemma gain (i : ℕ) : p.inc (i+1) + p.rate i = p.rate (i+1) := by
  rcases i with _|i
  · have := p.spread
    simp [inc,rate]; omega
  · simp [inc,rate]; ring

lemma monotone : Monotone p.rate := monotone_nat_of_le_succ (by
  intro i
  rw [← p.gain]
  exact Nat.le_add_left _ _)

lemma floor (i : ℕ) : p.floorRate ≤ p.rate i := p.monotone (Nat.zero_le i)

lemma pay_top : p.rate p.m = p.unit*p.m :=
  ite_eq_right (by have := p.depth; omega)

def label (i : ℕ) : Clock :=
  clock (p.inc i + 3) (p.surplus i) (by have := p.big; have := p.bound i; omega)
    (by have := p.gpos; unfold surplus; split <;> positivity)

def build : Tower := ⟨p.m,p.g,p.label,p.rate,p.wide,p.weight⟩

lemma size (i : ℕ) (hi : i ≤ p.m) : p.wide i ≤ p.wide p.m := by
  unfold wide
  have := p.monotone hi
  have := Nat.mul_le_mul_right p.g (area_inc p.m (8*p.K) hi)
  omega

lemma combined (i : ℕ) : (p.build.layer i).R = p.rate (i+1)+3 := by
  change p.inc (i+1)+3+p.rate i = _
  have := p.gain i
  omega

lemma total (i : ℕ) : (p.build.layer i).H = p.wide (i+1) := by
  change 2*(p.inc (i+1)+3)+p.surplus (i+1)+p.wide i+2 = _
  rw [surplus,ite_eq_right (Nat.succ_ne_zero i),wide,wide,area,← p.gain]
  ring

lemma enough (i : ℕ) : 6 ≤ (p.label i).e := by
  change 6 ≤ p.inc i+3
  have := p.big; have := p.bound i; omega

lemma prices {i j : ℕ} (h : i < j) : (p.build.layer i).R ≤ p.weight j * p.g := by
  rw [combined,rate,ite_eq_right (Nat.succ_ne_zero i),unit,weight]
  linarith only [p.gpos,Nat.mul_le_mul_left (8*p.K*p.g^2) h]

end Plan

end Erdos749.HarmonicTower
