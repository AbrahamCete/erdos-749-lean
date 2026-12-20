import Erdos749.DuetFare

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Duet

structure Plan extends Cycle 2 where
  g : ℕ
  many : 1 ≤ g
  orders : 2^m ≤ 2*g
  large : 16384 ≤ 3*B*g
  slack : toCycle.width + 5 ≤ 3*B*g

namespace Plan
variable (a : Plan) {k l : ℕ}

def e := 3*a.B*a.g
def net := a.e - (a.width+4)
def D := 2*a.e+2
def clock := Relay.makeClock a.e a.large
def start := (4*a.total+3) * (a.clock.start+4*a.total+3)

lemma start_le : a.total ≤ a.start := le_trans (by omega : a.total ≤ 4*a.total+3)
  (Nat.le_mul_of_pos_right _ (by omega))

lemma late (hk : a.start ≤ k) (i : Fin a.m) :
    a.clock.start ≤ a.level k i ∧ k < 2^(a.level k i) := by
  have hh := (a.ratio k).trans_le (Nat.mul_le_mul_left _ (a.bottom (a.start_le.trans hk) i))
  have hz : a.clock.start+4*a.total+3 < a.level k i :=
    lt_of_mul_lt_mul_left' (hk.trans_lt hh)
  refine ⟨by omega,lt_of_lt_of_le hh ?_⟩
  apply le_trans _ (a.clock.s.polynomial (by change a.clock.start ≤ _; omega))
  have hr : 4 ≤ a.clock.s.e := a.clock.many
  nlinarith [Nat.mul_le_mul_right (a.level k i) hr]

abbrev code : Relay.Frames where
  m := a.m
  load := a.level
  lamp := a.light
  mono := a.mono
  total := a.levels
  at_row := a.at_row
  time := id
  early := fun _ => le_rfl
  ordered := id
  pace := fun _ => le_rfl
  e := a.e
  e_large := a.large
  start := a.start
  ready := a.late

lemma balance (hl : a.start ≤ l) (ht : l < k) :
    a.code.size (a.region k l) l + a.e*(k-l) + 8*k + (3*k)*(a.g+1) ≤
      a.D*(k-l) + a.fare k l*a.g := by
  have hm := Nat.mul_le_mul_right a.g (a.traffic ht.le (a.start_le.trans hl))
  have hb : a.code.size (a.region k l) l ≤ a.e * (∑ i ∈ a.region k l, a.level l i) :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hg := Nat.mul_le_mul_left k a.many
  unfold D e at *
  linarith only [hm,hb,hg,Nat.zero_le k,Nat.zero_le (k-l)]

abbrev kit : Pulse.Kit where
  code := a.code
  instant := fun _ => rfl
  g := a.g
  price := a.fare
  region := a.region
  frozen := fun hl h _ hi => (a.frozen h.le (a.start_le.trans hl) hi).symm.le
  balance := fun hl ht => a.balance hl ht

lemma net_pos : 1 ≤ a.net := by
  have := a.slack
  unfold net e
  omega

end Plan

end Erdos749.Duet
