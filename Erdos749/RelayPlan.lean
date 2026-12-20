import Erdos749.RelayTraffic

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Relay

structure Plan extends Wheel where
  g : ℕ
  hg : 128 ≤ g
  orders : 2^m ≤ 2*g

namespace Plan
variable (a : Plan) {k l : ℕ}

def e := 128 * (a.m * a.g)
def h := 2 * a.e + 2
def b : ℕ := 3072
def D := a.h + b + 1
def lag (k : ℕ) := (24 * k) / (a.m * a.g)
def time (k : ℕ) := k - a.lag k
def rate := a.e - 3
def net := a.e - (b+4)

lemma large : 128 ≤ a.m * a.g := a.hg.trans (Nat.le_mul_of_pos_left _ a.pos)
lemma e_large : 16384 ≤ a.e := Nat.mul_le_mul_left 128 a.large
lemma rate_room : 1 ≤ a.net ∧ a.net < a.rate := by
  have := a.e_large
  unfold net rate b
  omega

def clock : Clock where
  h := a.h
  e := a.e
  room := by unfold h; omega
  many := le_trans (by decide) a.e_large

lemma lag_budget (k : ℕ) : a.e * a.lag k ≤ b*k := by
  have hh := Nat.mul_div_le (24*k) (a.m*a.g)
  unfold lag e b
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left 128 hh).trans (by ring_nf; omega)

lemma lag_small (k : ℕ) : 2*a.lag k ≤ k := by
  have hh := Nat.mul_le_mul_right (a.lag k) a.e_large
  have := a.lag_budget k
  unfold b at *
  omega

lemma early (k : ℕ) : a.time k ≤ k := Nat.sub_le _ _
lemma late (k : ℕ) : k ≤ 2*a.time k := by
  have := a.lag_small k
  unfold time
  omega

lemma ordered (hl : l ≤ k) : a.time l ≤ a.time k := by
  have hp := a.large
  have hh : 24*k ≤ 24*l+(a.m*a.g)*(k-l) := by
    have := Nat.mul_le_mul_right (k-l) hp
    omega
  have hi := Nat.div_le_div_right (c := a.m*a.g) hh
  rw [Nat.add_mul_div_left _ _ (by omega)] at hi
  unfold time lag
  omega

lemma pace (hl : l ≤ k) : a.time k - a.time l ≤ k-l := by
  have hi := Nat.div_le_div_right (c := a.m*a.g) (Nat.mul_le_mul_left 24 hl)
  unfold time lag
  omega

lemma open_budget (hl : l < a.time k) : b*k ≤ a.e*(k-l) := by
  have hj : a.lag k < k-l := by unfold time at hl; omega
  have hr := a.large
  have hh := (Nat.div_lt_iff_lt_mul (by omega : 0 < a.m*a.g)).mp hj
  unfold b e
  rw [mul_assoc,mul_comm (a.m*a.g)]
  exact le_trans (by ring_nf; omega : 3072*k ≤ 128*(24*k)) (Nat.mul_le_mul_left _ hh.le)

lemma profit (k : ℕ) : a.net*k + k ≤ a.rate*a.time k := by
  have ht := Nat.mul_le_mul_left a.e (a.lag_small k)
  have := a.lag_budget k
  have := a.e_large
  have := Nat.mul_le_mul_right k a.e_large
  unfold net rate time b at *
  rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_sub]
  have := Nat.mul_le_mul_left 3 (a.early k)
  unfold time at this
  omega

def start :=
  2 * a.m * (4 * (a.clock.start + a.m + 32) + 1) + 16

lemma init (hk : a.start ≤ k) : 16 ≤ k ∧ a.m ≤ k := by
  have : 2*a.m ≤ 2*a.m*(4*(a.clock.start+a.m+32)+1) := Nat.le_mul_of_pos_right _ (by omega)
  unfold start at hk
  omega

def cycles (k : ℕ) (i : Fin a.m) := a.load (a.time k) i
lemma cycles_ready (hk : a.start ≤ k) (i : Fin a.m) :
    a.clock.start ≤ a.cycles k i ∧ k < 2^(a.cycles k i) := by
  have hi : a.m * (4 * (a.clock.start + a.m + 32) + 1) ≤ a.time k := by
    have := a.late k
    unfold start at hk
    rw [mul_assoc] at hk
    omega
  have hm := a.growth _ hi i
  have hd := a.right (a.time k)
  have hz := a.low (a.time k) i
  have hk' := a.late k
  unfold cycles
  refine ⟨by omega, lt_of_lt_of_le ?_ (a.clock.s.polynomial (by change a.clock.start ≤ _; omega))⟩
  have H := Nat.mul_le_mul (show a.m ≤ a.load (a.time k) i by omega)
    (show 4*a.z (a.time k)+1 ≤ 4*a.load (a.time k) i+1 by omega)
  have Hr : 4 ≤ a.clock.s.e := a.clock.many
  nlinarith [Nat.mul_le_mul_right (a.load (a.time k) i) Hr]

end Plan

end Erdos749.Relay
