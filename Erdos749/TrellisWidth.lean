import Erdos749.TrellisCyclic
import Mathlib.NumberTheory.Bertrand

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis


variable {m p N : ℕ}

set_option exponentiation.threshold 10240

theorem radix_prime (hm : 12500 ≤ m) :
    ∃ p : ℕ, p.Prime ∧ 9 ≤ p ∧ 2^(m/2500-1) ≤ p ∧ p^5000 ≤ 4^m ∧ 4^m ≤ 2^10000 * p^5000 := by
  let v := m/2500 - 1
  obtain ⟨p,hp,ho,hr⟩ := Nat.exists_prime_lt_and_le_two_mul (2^v) (by positivity)
  have hv : 4 ≤ v := by unfold v; omega
  have he : 2*2^v = 2^(v+1) := (pow_succ' _ _).symm
  have he' : (4 : ℕ)^m = 2^(2*m) := by rw [pow_mul]; rfl
  refine ⟨p,hp,?_,ho.le,?_,?_⟩
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) hv
    omega
  · rw [he']
    refine (Nat.pow_le_pow_left (hr.trans_eq he) _).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold v; omega)
  · rw [he']
    refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ho.le 5000))
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold v; omega)

lemma width_low (h : p^5000 ≤ 4^m) : p^2500 ≤ 2^m := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul, ← pow_mul, Nat.mul_comm m, pow_mul 2 2 m]
  exact h

lemma width_high (h : 4^m ≤ 2^10000 * p^5000) : 2^m ≤ 2^5000 * p^2500 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul, Nat.mul_comm m, pow_mul 2 2 m, mul_pow, ← pow_mul 2 5000 2, ← pow_mul p 2500 2]
  exact h

end Erdos749.Trellis
