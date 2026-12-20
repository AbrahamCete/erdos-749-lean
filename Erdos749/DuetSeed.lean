import Erdos749.DuetRun

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Duet

open Erdos749.Pulse (initWeight partial_sum stagger)

variable {m B d g : ℕ}

lemma steady (hm : 0 < m) (hB : 0 < B) (hp : 4*B^m ≤ (B+d)^m) :
    ∀ i < m, 3*B*initWeight m B d i ≤ d*((stagger hm hB d).total+
      3*(stagger hm hB d).init i) := by
  intro i hi
  have he : 3*B^m ≤ d * (∑ j ∈ range m, initWeight m B d j) := by
    have hh := partial_sum (B := B) (d := d) (le_refl m)
    rw [Nat.sub_self,pow_zero,mul_one] at hh
    omega
  change _ ≤ d*((∑ j ∈ range m, initWeight m B d j) +
    3*(∑ j ∈ range i, initWeight m B d j))
  have hh := partial_sum (B := B) (d := d) hi.le
  have hi' : B * initWeight m B d i = (B+d)^i * B^(m-i) := by
    rw [show m-i = m-(i+1)+1 by omega,pow_succ]
    unfold initWeight; ring
  linarith

lemma stair (i : ℕ) (hi : i+1 < m) :
    initWeight m B d i ≤ initWeight m B d (i+1) := by
  unfold initWeight
  rw [show m-(i+1) = m-(i+1+1)+1 by omega,pow_succ,pow_succ (B+d)]
  calc
    _ = (B+d)^i * B * B^(m-(i+1+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

lemma wrap (hm : 0 < m) (hp : (B+d)^(m-1) ≤ 4*B^(m-1)) :
    initWeight m B d (m-1) ≤ 4 * initWeight m B d 0 := by
  unfold initWeight
  simpa only [Nat.sub_add_cancel hm,Nat.sub_self,pow_zero,mul_one,one_mul] using hp

def scheme (hm : 0 < m) (hB : 0 < B) (hp : 4*B^m ≤ (B+d)^m)
    (hw : (B+d)^(m-1) ≤ 4*B^(m-1))
    (hg : 1 ≤ g) (ho : 2^m ≤ 2*g) (he : 16384 ≤ 3*B*g)
    (hs : 3*d+21 ≤ 3*B*g) : Plan :=
  ⟨⟨stagger hm hB d,B,d,stair,wrap hm hw,steady hm hB hp⟩,g,hg,ho,he,hs⟩

end Erdos749.Duet
