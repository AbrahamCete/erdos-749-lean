import Erdos749.PulseRun

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Pulse

/-! A rational ratio greater than the m-th root of two gives a
fully integral starting profile meeting the burst budget. -/

variable {m B d g : ℕ}

def initWeight (m B d i : ℕ) := (B+d)^i * B^(m-(i+1))

def stagger (hm : 0 < m) (hB : 0 < B) (d : ℕ) : Dial where
  m := m
  pos := hm
  w := initWeight m B d
  live := by intro i _; unfold initWeight; positivity

lemma partial_sum {i : ℕ} (hi : i ≤ m) :
    d * (∑ j ∈ range i, initWeight m B d j) + B^m = (B+d)^i * B^(m-i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ,mul_add,add_right_comm,ih (by omega),pow_succ,
      show m-i = m-(i+1)+1 by omega,pow_succ]
    unfold initWeight
    ring

lemma meets (hm : 0 < m) (hB : 0 < B) (hp : 2*B^m ≤ (B+d)^m) :
    (stagger hm hB d).Paced B d := by
  intro i hi
  change i < m at hi
  have he : B^m ≤ d * (∑ j ∈ range m, initWeight m B d j) := by
    have hh := partial_sum (B := B) (d := d) (le_refl m)
    rw [Nat.sub_self,pow_zero,mul_one] at hh
    omega
  rw [mul_add]
  change B * initWeight m B d i ≤ d * (∑ j ∈ range m, initWeight m B d j) +
    d * (∑ j ∈ range i, initWeight m B d j)
  apply le_trans _ (Nat.add_le_add_right he _)
  rw [add_comm (B^m),partial_sum hi.le,show m-i = m-(i+1)+1 by omega,pow_succ]
  unfold initWeight
  exact le_of_eq (by ring)

def scheme (hm : 0 < m) (hB : 0 < B) (hp : 2*B^m ≤ (B+d)^m)
    (hg : 1 ≤ g) (ho : 2^m ≤ 2*g) (he : 16384 ≤ B*g)
    (hs : 3*d+21 ≤ B*g) : Plan :=
  ⟨stagger hm hB d, B, d, g, hg, ho, he, hs, meets hm hB hp⟩

end Erdos749.Pulse
