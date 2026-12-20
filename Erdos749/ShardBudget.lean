import Erdos749.ShardSphere
import Erdos749.CascadeInstall

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Shard

/-! A rank-two band budget. We retain the existing prime frames
and canonical pool. Only the shear and its quantitative test change. -/

variable (a : Pulse.Kit) {k l N : ℕ}

abbrev fieldSize := ambient (a.D+1)
abbrev Matrix := Row (fieldSize a)

lemma room : 4*2^a.D ≤ fieldSize a := by
  have hh := (ambient_bounds (a.D+1)).2.1
  rw [pow_succ] at hh
  unfold fieldSize
  omega

lemma wide : 2^a.D ≤ fieldSize a :=
  (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans (room a)

lemma range_bound : fieldSize a ≤ 2^(a.D+3) := by
  have hh := (ambient_bounds (a.D+1)).2.2
  rw [radixFor,show a.D+1+4 = a.D+3+2 by omega,pow_add _ _ 2] at hh
  unfold fieldSize
  omega

def lens : Lens (fieldSize a) where
  b := 2^(a.e+1)
  pos := by positivity
  room := by
    rw [← pow_add,show a.e+1+(a.e+1) = a.D by unfold Pulse.Kit.D; omega]
    exact room a

lemma square : (lens a).b * (lens a).b = 2^a.D := by
  change 2^(a.e+1)*2^(a.e+1) = _
  rw [← pow_add]
  congr 1
  unfold Pulse.Kit.D
  omega

lemma raw {u : Word} (hu : u ∈ a.full k) :
    Short k ((lens a).b*(lens a).b) u := by
  rw [square]
  exact a.code.small univ k _ hu

lemma fits (k l) : (lens a).Fits k l (a.whole k l) := by
  intro x hx
  obtain ⟨hu,hv⟩ := mem_product.mp hx
  exact ⟨raw a hu,raw a hv⟩

lemma bounded (k l) : (lens a).Fits k l (a.pool k l) :=
  fun _ hx => fits a k l _ (a.sub _ _ hx)

def Thin (R : Matrix a) (k l : ℕ) :=
  ∀ x ∈ a.pool k l, ((lens a).cluster R k l (a.pool k l) x).card ≤ 2^(3*k)
def Rare (P : Price) (R : Matrix a) (k l : ℕ) :=
  ((lens a).triples R k l (a.pool k l)).card * 2^(5*k+(3*k)*(a.g+1)) ≤ 2^(a.rate*k+P k l*a.g)
def Ready (P : Price) (R : Matrix a) (k l : ℕ) := Thin a R k l ∧ Rare a P R k l

def Funded (P : Price) := ∀ {k l}, a.start ≤ l → l < k →
  a.bill k l + 2*(a.e*(k-l)) + 8*k + (3*k)*(a.g+1) ≤ 2*(a.D*(k-l)) + P k l*a.g

lemma thin_risk (hN : 2*k ≤ N) (hk : deadline (fieldSize a) a.D ≤ k)
    (hl : a.start ≤ l) (ht : l < k) :
    Risk (space (fieldSize a) N) (2^(4*k)) (fun w => Thin a (extend w) k l) := by
  have hc : (a.pool k l).card ≤ 2^(a.D*(2*k)) := by
    apply (a.pool_count hl ht).trans
    apply Nat.pow_le_pow_right (by decide)
    have h₁ := (a.size_le k l).trans (Nat.mul_le_mul_left _ ht.le)
    have h₂ : a.rate*k ≤ a.e*k := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    unfold Pulse.Kit.D
    linarith
  have hm : ∀ x ∈ a.pool k l,
      ((a.pool k l).filter (Aligned l x)).card ≤ 2^(0+4)*(fieldSize a)^(k-l) := by
    intro x hx
    apply (a.mates ht x hx).trans
    rw [pow_mul]
    have he := (Nat.pow_le_pow_right (by decide) (by unfold Pulse.Kit.D; omega : a.e ≤ a.D)).trans (wide a)
    exact (Nat.pow_le_pow_left he _).trans (Nat.le_mul_of_pos_left _ (by decide))
  have hh := (lens a).maximum hN (bounded a k l) hk hc hm
  rw [zero_add] at hh
  exact hh

end Erdos749.Shard
