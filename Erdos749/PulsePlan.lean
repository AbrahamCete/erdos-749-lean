import Erdos749.PulseTraffic
import Erdos749.RelayPins

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Pulse

/-! No lag and no appended tag digits: reserve a small entropy
budget for sparse thinning of the full upper alphabet instead. -/

structure Plan extends Dial where
  B : ℕ
  d : ℕ
  g : ℕ
  many : 1 ≤ g
  orders : 2^m ≤ 2*g
  large : 16384 ≤ B*g
  slack : 3*d+21 ≤ B*g
  paced : toDial.Paced B d

namespace Plan
variable (a : Plan) {k l : ℕ}

def e := a.B * a.g
def b := 3 * a.d + 16
def rate := a.e - 3
def net := a.e - (a.b+4)
def D := 2*a.e+2
def clock := Relay.makeClock a.e a.large
def start := a.total * (2*(a.clock.start+a.total+16)+1)
def L (p : ℕ) := a.start + deadline p a.D

lemma start_le : a.total ≤ a.start := Nat.le_mul_of_pos_right _ (by omega)

lemma late (hk : a.start ≤ k) (i : Fin a.m) :
    a.clock.start ≤ a.load k i ∧ k < 2^(a.load k i) := by
  have hh := a.right k
  rw [a.zone (a.start_le.trans hk)] at hh
  have hz : a.clock.start+a.total+16 ≤ a.z k := by
    by_contra! h
    exact hh.not_ge ((Nat.mul_le_mul_left _ (by omega :
      a.z k + a.z k ≤ 2*(a.clock.start+a.total+16)+1)).trans hk)
  have he : a.z k ≤ a.load k i :=
    (Nat.le_mul_of_pos_left _ (a.live _ i.isLt)).trans (a.low _ _)
  refine ⟨by omega,lt_of_lt_of_le hh ?_⟩
  apply le_trans _ (a.clock.s.polynomial (by change a.clock.start ≤ _; omega))
  have hr : 4 ≤ a.clock.s.e := a.clock.many
  nlinarith [Nat.mul_le_mul_right (a.load k i) hr]

abbrev code : Relay.Frames where
  m := a.m
  load := a.load
  lamp := a.lamp
  mono := a.mono
  total := a.sum_load
  at_row := a.at_row
  time := id
  early := fun _ => le_rfl
  ordered := id
  pace := fun _ => le_rfl
  e := a.e
  e_large := a.large
  start := a.start
  ready := a.late

def full (k : ℕ) := a.code.words univ k
def region (k l : ℕ) := a.mobile l k
def bill (k l : ℕ) := a.code.size (a.region k l) l

lemma net_pos : 1 ≤ a.net := by
  have := a.slack
  unfold net e b
  omega

lemma supply (hk : a.start ≤ k) : (a.full k).card = 2^(a.rate*k) := by
  rw [full,a.code.words_size hk,a.code.size_all]; rfl

lemma size_le (k l : ℕ) : a.bill k l ≤ a.e*l := by
  have := a.code.sum_eq (a.region k l) l
  exact Nat.mul_le_mul (Nat.sub_le _ _) (by omega :
    a.code.weight (a.region k l) l ≤ l)

/-- This is the entire rate calculation. After paying for one
high collision, only the old mass of the two partial bursts can
remain. The extra 16 bits absorb the maximum and the union bounds. -/
lemma balance (hl : a.start ≤ l) (ht : l < k) :
    a.bill k l + a.e*(k-l) + 8*k + (3*k)*(a.g+1) ≤ a.D*(k-l) + a.b*k*a.g := by
  have hm := Nat.mul_le_mul_right a.g
    (a.traffic a.paced ht.le (a.start_le.trans hl))
  have hb : a.bill k l ≤ a.e * a.weight (a.mobile l k) l :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hg := Nat.mul_le_mul_left k a.many
  unfold D e b at *
  linarith only [hm,hb,hg,Nat.zero_le k,Nat.zero_le (k-l)]

end Plan

end Erdos749.Pulse
