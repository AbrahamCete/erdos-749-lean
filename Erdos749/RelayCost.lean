import Erdos749.RelayPlan

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Relay

namespace Plan
variable (a : Plan) {k l : ℕ}

abbrev Region := Finset (Fin a.m)
def Near (k l : ℕ) := a.m*(k-l) ≤ 12*k
def recent (k : ℕ) := a.mobile (a.time k - 12*k/a.m) (a.time k)
def region (k l : ℕ) : a.Region :=
  if a.Near k l then a.recent k else a.mobile (a.time l) (a.time k)

def size (s : a.Region) (k : ℕ) := a.rate * a.weight s (a.time k)
def rows (k l : ℕ) := a.e*(k-l) + b*k
def gross (s : a.Region) (k l : ℕ) :=
  a.size s k + b*k + (a.size s l + b*l)

lemma frozen_out (hl : l ≤ k) {i : Fin a.m} (hi : i ∉ a.region k l) :
    a.cycles l i = a.cycles k i := by
  apply a.frozen (a.ordered hl)
  intro h
  apply hi
  unfold region
  split_ifs with hn
  · have hh : k-l ≤ 12*k/a.m := (Nat.le_div_iff_mul_le a.pos).mpr (by rw [mul_comm]; exact hn)
    have := a.pace hl
    exact a.mem.mpr (lt_of_le_of_lt (a.mono (by omega : a.time k - 12*k/a.m ≤ a.time l) i)
      (a.mem.mp h))
  · exact h

lemma size_le (s : a.Region) (k : ℕ) : a.size s k ≤ a.e*k := by
  have := a.sum_eq s (a.time k)
  have := a.early k
  exact Nat.mul_le_mul (Nat.sub_le _ _) (by omega)

lemma near_mass (hk : a.start ≤ k) :
    a.m * a.weight (a.recent k) (a.time k) ≤ 22*k := by
  let v := a.time k
  let u := v - 12*k/a.m
  have h : u ≤ v := Nat.sub_le _ _
  have hx := a.traffic h
  have ht := a.transfer h
  have hy : 3 * a.weight (a.recent k) v ≤ 4*(12*k/a.m)+15*a.z v+3 := by
    unfold recent
    change 3 * a.weight (a.mobile u v) v ≤ _
    have : v ≤ u+12*k/a.m := by unfold u; omega
    omega
  have hs := a.left v
  have hz : v ≤ k := a.early k
  have := (a.init hk).2
  have hh := Nat.mul_div_le (12*k) a.m
  change a.m * a.weight (a.recent k) v ≤ _
  linarith only [Nat.mul_le_mul_left a.m hy, hs,hz,this,hh]

lemma near_cost (hk : a.start ≤ k) (hl : l < k) :
    a.size (a.recent k) l + b*l + 3*k*a.g + 8*k ≤ b*k*a.g := by
  have hr : a.size (a.recent k) l ≤ a.e * a.weight (a.recent k) (a.time k) :=
    Nat.mul_le_mul (Nat.sub_le _ _) (a.weight_mono _ (a.ordered hl.le))
  have hm := Nat.mul_le_mul_left (128*a.g) (a.near_mass hk)
  have hg := Nat.mul_le_mul_right k a.hg
  unfold e at hr
  unfold b
  linarith only [hr,hm,hg,hl]

lemma far_mass (hk : a.start ≤ k) (hl : l < k) (hn : ¬a.Near k l) :
    6 * a.weight (a.region k l) (a.time l) ≤ 5*(k-l) := by
  have hf : 12*k < a.m*(k-l) := lt_of_not_ge hn
  have hz := (a.left (a.time k)).trans (a.early k)
  have hh : 12*a.z (a.time k) < k-l := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le a.m)
    rw [mul_left_comm]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 12 hz) hf
  have hu := (a.init hk).2
  have hd : 12 < k-l := by
    have := Nat.mul_le_mul_left 12 hu
    by_contra! h
    have := Nat.mul_le_mul_left a.m h
    rw [mul_comm a.m 12] at this
    omega
  have := a.traffic (a.ordered hl.le)
  have := a.pace hl.le
  simp only [region, hn, ↓reduceIte]
  omega

lemma far_cost (hk : a.start ≤ k) (hl : l < k) (hn : ¬a.Near k l) :
    a.gross (a.region k l) k l + a.rows k l + 5*k ≤
      a.size (a.region k l) k + a.D*(k-l) := by
  have he : a.size (a.region k l) l ≤ a.e * a.weight (a.region k l) (a.time l) :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hh := Nat.mul_le_mul_left a.e (a.far_mass hk hl hn)
  have hf : 12*k < a.m*(k-l) := lt_of_not_ge hn
  have hu : 16384*a.m*(k-l) ≤ a.e*(k-l) := by
    exact Nat.mul_le_mul_right _ (by unfold e; nlinarith [Nat.mul_le_mul_left a.m a.hg])
  have hd : a.e*(k-l) ≥ 196608*k := by linarith only [hu,hf]
  unfold gross rows D h b
  linarith only [he,hh,hd,hl,Nat.zero_le (k-l)]

lemma row_budget (hl : l < a.time k) : a.rows k l ≤ a.D*(k-l) := by
  have h := a.open_budget hl
  unfold rows D Plan.h
  linarith only [h,Nat.zero_le (b*(k-l)),Nat.zero_le (k-l)]

lemma entropy (s : a.Region) (hl : l ≤ k) :
    a.gross s k l ≤ a.D*(2*k) := by
  unfold gross D h
  linarith only [a.size_le s k,a.size_le s l,Nat.mul_le_mul_left b hl,
    Nat.mul_le_mul_left a.e hl,Nat.zero_le k,Nat.zero_le (a.e*k)]

end Plan

end Erdos749.Relay
