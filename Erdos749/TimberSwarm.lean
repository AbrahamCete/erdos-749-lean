import Erdos749.TimberPair

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Timber
open Trellis Harbor Splice

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}

def flock (n k : ℕ) := k * 2^(lane n).gap / count n + 1

lemma flock_pos (n k : ℕ) : 0 < flock n k := Nat.succ_pos _

lemma flock_floor (h : Mature n) (k : ℕ) : k*2^(lane n).gap ≤ flock n k * count n := by
  rw [mul_comm (flock _ _)]
  exact (Nat.lt_mul_div_succ _ (count_pos h)).le

lemma flock_cap (h : Mature n) (hk : 0 < k) : flock n k * count n ≤ 2*k*2^(lane n).gap := by
  have he := (count_upper h).trans (Nat.le_mul_of_pos_left _ hk)
  rw [flock, Nat.succ_mul, mul_assoc, two_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self ..) he

lemma flock_few (h : Mature n) (hk : 0 < k) : flock n k ≤ 2*k*purse n := by
  apply Nat.le_of_mul_le_mul_right _ (count_pos h)
  rw [mul_assoc (2*k)]
  exact (flock_cap h hk).trans (Nat.mul_le_mul_left _ (count_lower h))

lemma flock_short (h : Mature n) (hp : 2 ≤ purse n) (hk : 0 < k) (hu : k ≤ purse n) :
    flock n k ≤ purse n ^ 3 := by
  apply (flock_few h hk).trans
  rw [pow_succ, sq]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hp hu)

lemma flock_budget (h : Mature n) (hk : 0 < k) (hv : v ≤ 2^(lane n).width) :
    2*flock n k*(v*count n) ≤ 4*k*2^n := by
  calc
    _ = 2*(flock n k * count n)*v := by ring
    _ ≤ 2*(2*k*2^(lane n).gap)*2^(lane n).width :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (flock_cap h hk)) hv
    _ = _ := by
      rw [mul_comm _ (2^(lane n).width)]
      rw [show 4*k*2^n = 4*k*(2^(lane n).width*2^(lane n).gap) by
        rw [← pow_add,Lane.width_gap]]
      ring

lemma flock_volume (h : Mature n) {Q : ℕ} (hv : 2^(lane n).width ≤ Q*v) :
    k*2^n ≤ Q*(flock n k*(v*count n)) := by
  calc
    _ = k*2^(lane n).gap*2^(lane n).width := by
      rw [mul_assoc,mul_comm (2^(lane n).gap), ← pow_add,Lane.width_gap]
    _ ≤ flock n k * count n * (Q*v) := Nat.mul_le_mul (flock_floor h k) hv
    _ = _ := by ring


lemma flock_mass (h : Mature n) {Q C : ℕ} (hC : 0 < C) (hk : 0 < k)
    (hv : 2^(lane n).width ≤ Q*v) :
    0 < mean (Word n) (flock n k) (v*count n) ∧
      4*C ≤ localMiss Q C k * mean (Word n) (flock n k) (v*count n) := by
  let M := mean (Word n) (flock n k) (v*count n)
  have he : (k:ℝ)*2^n ≤ Q*(flock n k*(v*(count n:ℝ))) := by
    exact_mod_cast flock_volume (k := k) h hv
  have hh : (k:ℝ)^2 ≤ Q^2*M := by
    dsimp [M]
    rw [mean_eq,word_card,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul,
      ← mul_div_assoc,le_div_iff₀ (by positivity)]
    have ht := pow_le_pow_left₀ (by positivity) he 2
    rw [mul_pow,mul_pow,← pow_mul,mul_comm n 2,pow_mul,show (2:ℝ)^2=4 by norm_num] at ht
    exact ht
  have hp := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hh) (sq_nonneg _)
  refine ⟨hp,?_⟩
  rw [localMiss,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4*(C:ℝ))).trans_eq
    (by dsimp only [M];ring)

set_option exponentiation.threshold 1024 in
lemma flock_scale {B : ℝ} (h : Mature n) (hp : 2 ≤ purse n)
    (hk : 0 < k) (hu : k ≤ purse n)
    (ha : (lane n).width ≤ 2^(lane n).bump) (hb : 8*B ≤ (lane n).width) :
    Scale (lane n) (flock n k) B := by
  refine ⟨h.low_pos,h.thin,h.lag_cost,ha,flock_pos ..,
    (flock_short h hp hk hu).trans ?_,hb.trans (by exact_mod_cast ha)⟩
  exact (Nat.pow_le_pow_right (purse_pos n) (by decide : 3 ≤ 800)).trans
    (h.width_reserve.trans ha)

end Erdos749.Timber
