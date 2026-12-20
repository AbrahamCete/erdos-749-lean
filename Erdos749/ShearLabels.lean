import Erdos749.ShearDigits
import Mathlib.Combinatorics.Pigeonhole

/-! Source primes with a common integer logarithm tag and a common
squared radius of the raw digit vector. -/

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Shear

lemma primes_two_pow {b : ℕ} (h : 0 < b) :
    2^b ≤ (2^b).primeCounting * b + (b+1) := by
  let P := (2^b:ℕ)
  have hp : (1:ℝ) < P := by
    exact_mod_cast (show 1 < P from one_lt_pow₀ (by norm_num) h.ne')
  have hp' : (P:ℝ) = 2^b := by simp [P]
  have hl := Chebyshev.pi_ge P
  rw [div_le_iff₀ (Real.log_pos hp)] at hl
  have he : log ((P:ℝ)+1) ≤ ((b:ℝ)+1) * log 2 := by
    have hh := Real.log_le_log (by linarith : 0 < (P:ℝ)+1)
      (show (P:ℝ)+1 ≤ P*2 by linarith)
    rw [Real.log_mul (by linarith) (by norm_num),hp',log_pow] at hh
    rw [hp']
    linarith
  have hd : log P = b*log 2 := by rw [hp',log_pow]
  rw [hd] at hl
  have hz : (P:ℝ) ≤ (P.primeCounting:ℝ)*b+(b+1) := by
    apply le_of_mul_le_mul_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2))
    linarith
  exact_mod_cast hz

lemma supply {k : ℕ} (hk : 256 ≤ k) :
    2^(bits k - 2*k) ≤ (roof k).primesLE.card := by
  have hb := (bits_large hk).1
  have he : bits k + 1 ≤ 2^k := by
    have := bits_small hk
    have := sq_two k (by omega)
    omega
  have hi := primes_two_pow (b := bits k) (by omega)
  rw [Nat.primesLE_card_eq_primeCounting]
  by_contra! h
  have hh : (roof k).primeCounting * bits k ≤ (2:ℕ)^(bits k-2*k) * 2^k :=
    Nat.mul_le_mul h.le (by omega)
  have hx : 2^(bits k-2*k)*2^k + 2^k < (2:ℕ)^bits k := by
    rw [← pow_add]
    have hn : (2:ℕ)^k ≤ 2^(bits k-2*k+k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hq : (2:ℕ)^(bits k-2*k+k+1) < 2^bits k := Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [pow_succ] at hq
    omega
  unfold roof at hh
  omega

def radius (k p : ℕ) := ∑ i ∈ range k, (x i p)^2

lemma radius_lt (k p : ℕ) : radius k p < 2^(5*k) := by
  have he : radius k p ≤ ∑ _i ∈ range k, (2^(2*k):ℕ)^2 := by
    apply sum_le_sum
    intro i hi
    have hh := mem_range.mp hi
    exact Nat.pow_le_pow_left ((x_lt i p).le.trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))) 2
  rw [sum_const,card_range,smul_eq_mul,← pow_mul] at he
  refine lt_of_le_of_lt he ?_
  have h := Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self (n := k))
    (by positivity : 0 < (2:ℕ)^(2*k*2))
  rwa [← pow_add,show k+2*k*2 = 5*k by omega] at h

lemma tag_lt {k p : ℕ} (hk : 256 ≤ k) (hp : p ≤ roof k) (hp' : 0 < p) : tag p < 2^k := by
  have he : (tag p:ℝ) ≤ bits k := by
    refine le_trans (Nat.floor_le (Real.log_natCast_nonneg p)) ?_
    have hl := Real.log_le_log (by positivity : 0 < (p:ℝ)) (by exact_mod_cast hp : (p:ℝ) ≤ roof k)
    unfold roof at hl
    push_cast at hl
    rw [Real.log_pow] at hl
    apply le_trans hl
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
  have ht : tag p ≤ bits k := by exact_mod_cast he
  have := bits_small hk
  have := sq_two k (by omega)
  omega

structure Selected (k : ℕ) (s : Finset ℕ) : Prop where
  many : 2^(bits k-8*k) ≤ s.card
  prime : ∀ p ∈ s, p.Prime
  size : ∀ p ∈ s, p ≤ roof k
  common : ∀ p ∈ s, ∀ q ∈ s, tag p = tag q ∧ radius k p = radius k q

lemma select_primes {k : ℕ} (hk : 256 ≤ k) : ∃ s, Selected k s := by
  let T := range (2^k) ×ˢ range (2^(5*k))
  let S := (roof k).primesLE
  let f := fun p => (tag p,radius k p)
  have he : ∀ p ∈ S, f p ∈ T := by
    intro p hp
    exact mem_product.mpr ⟨mem_range.mpr (tag_lt hk (Nat.le_of_mem_primesLE hp)
      (Nat.prime_of_mem_primesLE hp).pos),mem_range.mpr (radius_lt _ _)⟩
  have hm : T.card * 2^(bits k-8*k) ≤ S.card := by
    apply le_trans _ (supply hk)
    rw [show T.card = 2^k * 2^(5*k) by simp [T],← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by norm_num)
    have := (bits_large hk).1
    omega
  have ht : T.Nonempty := ⟨(0,0),mem_product.mpr ⟨mem_range.mpr (by positivity),
    mem_range.mpr (by positivity)⟩⟩
  obtain ⟨y,_,hy⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to he ht hm
  refine ⟨_,hy,fun p hp => Nat.prime_of_mem_primesLE (mem_filter.mp hp).1,
    fun p hp => Nat.le_of_mem_primesLE (mem_filter.mp hp).1,?_⟩
  intro p hp q hq
  exact Prod.mk.inj ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)

def shell (k : ℕ) := if hk : 256 ≤ k then (select_primes hk).choose else ∅

theorem selected {k : ℕ} (h : 256 ≤ k) : Selected k (shell k) := by
  rw [shell,dite_eq_left h]
  exact (select_primes h).choose_spec

lemma shell_inj {k p q : ℕ} (hk : 256 ≤ k) (hp : p ∈ shell k) (hq : q ∈ shell k)
    (he : ∀ i < k, x i p = x i q) : p = q := by
  have hs := selected hk
  exact digits_inj (hs.prime p hp).pos (hs.prime q hq).pos
    ((hs.size _ hp).trans_lt (roof_lt hk)) ((hs.size _ hq).trans_lt (roof_lt hk))
    (hs.common _ hp _ hq).1 he

end Erdos749.Shear
