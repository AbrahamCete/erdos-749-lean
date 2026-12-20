import Erdos749.SplitMass

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Split

/-! A Chebyshev bound with disjoint prime supplies across shells.
The low and high cutoffs are integral powers of two. -/

variable {k l : ℕ} {s t : ℝ} {on : ℕ → Prop}

def floorPrime (t : ℝ) (k) := 2^(bits t k-k/8)
def primes (t : ℝ) (k) := (roof t k).primesLE \ range (floorPrime t k)

lemma Rate.supply (a : Rate s t) (hk : start ≤ k) :
    2^(bits t k-k) ≤ (primes t k).card := by
  have hk' : 16384 ≤ k := hk
  have hb := (a.large hk).1
  have he : bits t k+1 ≤ 2^(k/16) := by
    have := a.small hk
    have := tiny hk
    omega
  have hf : 2^(bits t k-k) ≤ floorPrime t k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hc := card_le_card_sdiff_add_card (s := (roof t k).primesLE) (t := range (floorPrime t k))
  rw [card_range,Nat.primesLE_card_eq_primeCounting] at hc
  change _ ≤ (primes t k).card+_ at hc
  by_contra! h
  have hh : (roof t k).primeCounting * bits t k ≤ floorPrime t k*2*2^(k/16) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hs : floorPrime t k*2*2^(k/16)+2^(k/16) < 2^bits t k := by
    unfold floorPrime
    rw [← pow_succ,← pow_add]
    have hn : (2:ℕ)^(k/16) ≤ 2^(bits t k-k/8+1+k/16) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hq : (2:ℕ)^(bits t k-k/8+1+k/16+1) < 2^bits t k :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [pow_succ] at hq
    omega
  have := Shear.primes_two_pow (b := bits t k) (by omega)
  unfold roof at hh
  omega

lemma Rate.tag_lt (a : Rate s t) (hk : start ≤ k) {p : ℕ} (hp : p ≤ roof t k)
    (hp' : 0 < p) : Shear.tag p < 2^k := by
  have he : (Shear.tag p:ℝ) ≤ bits t k := by
    refine le_trans (Nat.floor_le (Real.log_natCast_nonneg p)) ?_
    have hl := Real.log_le_log (by positivity : 0 < (p:ℝ))
      (by exact_mod_cast hp : (p:ℝ) ≤ roof t k)
    unfold roof at hl
    push_cast at hl
    rw [Real.log_pow] at hl
    apply le_trans hl
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
  have ht : Shear.tag p ≤ bits t k := by exact_mod_cast he
  have := a.small hk
  have := Shear.sq_two k (show 8 ≤ k by exact (show 8 ≤ start by decide).trans hk)
  omega

structure ListOK (t : ℝ) (k : ℕ) (S : Finset ℕ) : Prop where
  many : 2^(bits t k-2*k) ≤ S.card
  prime : ∀ p ∈ S, p.Prime
  size : ∀ p ∈ S, floorPrime t k ≤ p ∧ p ≤ roof t k
  common : ∀ p ∈ S, ∀ q ∈ S, Shear.tag p = Shear.tag q

lemma Rate.pick (a : Rate s t) (hk : start ≤ k) :
    ∃ S, ListOK t k S := by
  have hh : ∀ p ∈ primes t k, Shear.tag p ∈ range (2^k) := by
    intro p hp
    have he := (mem_sdiff.mp hp).1
    exact mem_range.mpr (a.tag_lt hk (Nat.le_of_mem_primesLE he)
      (Nat.prime_of_mem_primesLE he).pos)
  have hm : (range (2^k)).card * 2^(bits t k-2*k) ≤ (primes t k).card := by
    refine le_trans ?_ (a.supply hk)
    rw [card_range,← pow_add]
    apply Nat.pow_le_pow_right (by norm_num)
    have := (a.large hk).1
    omega
  obtain ⟨z,_,hz⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to hh
    (nonempty_range_iff.mpr (by positivity)) hm
  refine ⟨_,hz,fun _ hp => Nat.prime_of_mem_primesLE (mem_sdiff.mp (mem_filter.mp hp).1).1,?_,?_⟩
  · intro p hp
    have he := mem_sdiff.mp (mem_filter.mp hp).1
    exact ⟨not_lt.mp (fun h => he.2 (mem_range.mpr h)),Nat.le_of_mem_primesLE he.1⟩
  exact fun _ hp _ hq => (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm

def Rate.pool (a : Rate s t) (k : ℕ) :=
  if hk : start ≤ k then (a.pick hk).choose else ∅

lemma Rate.good (a : Rate s t) (hk : start ≤ k) : ListOK t k (a.pool k) := by
  rw [Rate.pool,dite_eq_left hk]
  exact (a.pick hk).choose_spec

lemma Rate.disjoint (a : Rate s t) (hl : start ≤ l) (hkl : l < k) {p q : ℕ}
    (hp : p ∈ a.pool k) (hq : q ∈ a.pool l) : q < p := by
  refine ((a.good hl).size q hq).2.trans_lt (lt_of_lt_of_le ?_
    ((a.good (hl.trans hkl.le)).size p hp).1)
  apply Nat.pow_lt_pow_right (by norm_num : 1 < 2)
  have := a.separated hl hkl
  omega

lemma Rate.pool_size (a : Rate s t) (hk : start ≤ k) : (a.pool k).card ≤ roof t k := by
  apply le_trans _ (Nat.card_Icc 1 (roof t k) |>.trans (by omega)).le
  exact card_le_card fun p hp => mem_Icc.mpr
    ⟨((a.good hk).prime p hp).pos,((a.good hk).size p hp).2⟩

end Erdos749.Split
