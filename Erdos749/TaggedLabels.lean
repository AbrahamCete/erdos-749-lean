import Erdos749.TaggedDigits

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Tagged.Scheme

open Erdos749.Shear (tag primes_two_pow)
variable (s : Scheme)

def start := 16+2*(s.e+1)^2

lemma polynomial {k : ℕ} (hk : s.start ≤ k) :
    2*(s.e*k+1)^2 ≤ 2^k := by
  unfold start at hk
  have hm : s.e*k+1 ≤ (s.e+1)*k := by nlinarith
  calc
    _ ≤ 2*((s.e+1)*k)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)
    _ = (2*(s.e+1)^2)*k^2 := by ring
    _ ≤ k*k^2 := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 2^k := by
      have hh : 16 ≤ k := by omega
      clear hk hm
      induction k,hh using Nat.le_induction with
      | base => norm_num
      | succ k h ih =>
        rw [pow_succ (2:ℕ) k]
        nlinarith [Nat.mul_le_mul_right (k^2) h, Nat.mul_le_mul_right k h]

lemma supply {k : ℕ} (hk : s.start ≤ k) :
    (s.e*k+1)*2^((s.e-1)*k) ≤ (s.P k).primesLE.card := by
  have hd := s.polynomial hk
  have hr := s.rate_pos
  have hk' : 0 < k := by unfold start at hk; omega
  have hi := primes_two_pow (b := s.e*k) (by positivity)
  rw [P,Nat.primesLE_card_eq_primeCounting]
  by_contra! h
  have hh := Nat.mul_le_mul_right (s.e*k) h.le
  have he : (2:ℕ)^(s.e*k) = 2^k * 2^((s.e-1)*k) := by
    rw [← pow_add,Nat.sub_mul,one_mul,Nat.add_sub_of_le (by nlinarith : k ≤ s.e*k)]
  have hp := Nat.mul_le_mul_right (2^((s.e-1)*k)) hd
  have hq : s.e*k+1 ≤ (s.e*k+1)*2^((s.e-1)*k) := Nat.le_mul_of_pos_right _ (by positivity)
  have ht : 0 < (s.e*k+1)^2*2^((s.e-1)*k) := by positivity
  linarith only [hi,hh,he,hp,hq,ht]

lemma tag_le {k p : ℕ} (hp : p ≤ s.P k) (hp' : 0 < p) : tag p ≤ s.e*k := by
  have he : (tag p:ℝ) ≤ ↑(s.e*k) := by
    refine le_trans (Nat.floor_le (Real.log_natCast_nonneg p)) ?_
    have hl := Real.log_le_log (by positivity : 0 < (p:ℝ)) (by exact_mod_cast hp : (p:ℝ) ≤ s.P k)
    unfold P at hl
    rw [Nat.cast_pow,Real.log_pow] at hl
    apply le_trans hl
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by
      norm_num
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
  exact_mod_cast he

structure Selected (k : ℕ) (S : Finset ℕ) : Prop where
  many : s.start ≤ k → 2^((s.e-1)*k) ≤ S.card
  prime : ∀ p ∈ S, p.Prime
  size : ∀ p ∈ S, p ≤ s.P k
  common : ∀ p ∈ S, ∀ q ∈ S, tag p = tag q
  late : ∀ p ∈ S, s.start ≤ k

lemma select_primes (k : ℕ) : ∃ S, s.Selected k S := by
  by_cases hk : s.start ≤ k
  · let T := range (s.e*k+1)
    let S := (s.P k).primesLE
    have he : ∀ p ∈ S, tag p ∈ T := by
      intro p hp
      exact mem_range.mpr (Nat.lt_succ_iff.mpr (s.tag_le (Nat.le_of_mem_primesLE hp)
        (Nat.prime_of_mem_primesLE hp).pos))
    have hm : T.card * 2^((s.e-1)*k) ≤ S.card := by
      rw [show T.card = s.e*k+1 by simp [T]]
      exact s.supply hk
    have ht : T.Nonempty := ⟨0,mem_range.mpr (by omega)⟩
    obtain ⟨y,_,hy⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to he ht hm
    refine ⟨_,fun _ => hy,fun p hp => Nat.prime_of_mem_primesLE (mem_filter.mp hp).1,
      fun p hp => Nat.le_of_mem_primesLE (mem_filter.mp hp).1,?_,fun _ _ => hk⟩
    intro p hp q hq
    exact (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
  · exact ⟨∅,by constructor <;> simp [hk]⟩

def shell (k : ℕ) := (s.select_primes k).choose
theorem selected (k : ℕ) : s.Selected k (s.shell k) := (s.select_primes k).choose_spec

lemma shell_inj {k p q : ℕ} (hp : p ∈ s.shell k) (hq : q ∈ s.shell k)
    (he : ∀ i < k, s.x i p = s.x i q) : p = q := by
  have hs := s.selected k
  have hk := hs.late p hp
  unfold start at hk
  exact s.digits_inj (hs.prime p hp).pos (hs.prime q hq).pos
    ((hs.size _ hp).trans_lt (s.P_lt (by omega))) ((hs.size _ hq).trans_lt (s.P_lt (by omega)))
    (hs.common _ hp _ hq) he

lemma shell_size (k : ℕ) : (s.shell k).card ≤ s.P k := by
  have he : s.shell k ⊆ Icc 1 (s.P k) := fun p hp => mem_Icc.mpr
    ⟨((s.selected k).prime _ hp).pos,(s.selected k).size _ hp⟩
  simpa [Nat.card_Icc] using card_le_card he

end Erdos749.Tagged.Scheme
