import Erdos749.MixedScale

open Finset Real Erdos749.Packets Erdos749.Janson
open scoped Classical
noncomputable section
namespace Erdos749.Mixed

/-!
Integer certificates for the finite budget test. No numerical estimate
for an exponential or logarithm is needed in the construction itself.
-/

variable {P p s k q b M A C R : ℕ}

lemma price_bound (hs : 0 < s) (h : k*q ≤ R*s) (ht : k^3*q + C*(1+R)^k ≤ A) :
    budget k s q C ≤ (A:ℝ) := by
  have hh : (k:ℝ)*q/s ≤ R := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast h)
  calc
    _ ≤ (k:ℝ)^3*q + C*(1+(R:ℝ))^k := by unfold budget; gcongr
    _ ≤ _ := by exact_mod_cast ht

lemma self_bound (h : 16*M ≤ R^b) (hq : R*(2*M*k^2) ≤ q^2) :
    16*M*(2*M*k^2)^b ≤ q^(2*b) := by
  rw [pow_mul]
  exact (Nat.mul_le_mul_right _ h).trans <| by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hq _

variable {u : ℕ}

lemma log_price (hk : 256 ≤ k) (hu : 0 < u) (hs : 0 < s) (he : p = k^12*u^2*s)
    (hp : (k*u)^(20*k) ≤ p) :
    budget k s (k^3*u*p) (((k*u)^(2*k):ℕ) : ℝ) ≤ ((2*k^6*u*p:ℕ) : ℝ) := by
  have hk₀ : 0 < k := by omega
  have hku := Nat.le_mul_of_pos_right k hu
  have ht : 1 + k^16*u^3 ≤ (k*u)^17 := by
    have hh := Nat.mul_le_mul_right ((k*u)^16) (by omega : 2 ≤ k*u)
    have hl : k^16*u^3 ≤ (k*u)^16 := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hu (by decide))
    rw [show (k*u)^17=k*u*(k*u)^16 by ring]
    have := (by positivity : 0 < (k*u)^16)
    omega
  apply price_bound (R := k^16*u^3) hs (by rw [he]; exact le_of_eq (by ring))
  have hl : (k*u)^(2*k)*(1+k^16*u^3)^k ≤ p := by
    calc
      _ ≤ (k*u)^(2*k)*((k*u)^17)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
      _ = (k*u)^(2*k+17*k) := by rw [pow_add,pow_mul (k*u) 17]
      _ ≤ _ := (Nat.pow_le_pow_right (by positivity) (by omega : 2*k+17*k ≤ 20*k)).trans hp
  have hh : p ≤ k^6*u*p := Nat.le_mul_of_pos_left _ (by positivity)
  exact (Nat.add_le_add_left (hl.trans hh) _).trans (le_of_eq (by ring))

lemma log_entropy (hk : 256 ≤ k) (hu : 0 < u) (hs : 0 < s) (he : p = k^12*u^2*s) :
    4*(2*k^6*u*p)*(128*k^2*u*(k*s)+2) ≤ p^2 := by
  have hk₀ : 0 < k := by omega
  have ht : 128*k^2*u*(k*s)+2 ≤ 130*k^3*u*s := by
    have hh : 0 < k^3*u*s := by positivity
    linarith only [hh]
  have hb : 1040 ≤ k^3 := (by decide : 1040 ≤ 256^3).trans (Nat.pow_le_pow_left hk _)
  calc
    _ ≤ 4*(2*k^6*u*p)*(130*k^3*u*s) := Nat.mul_le_mul_left _ ht
    _ = 1040*(k^9*u^2*p*s) := by ring
    _ ≤ k^3*(k^9*u^2*p*s) := Nat.mul_le_mul_right _ hb
    _ = p^2 := by rw [he]; ring

lemma log_self (hk : 256 ≤ k) (hu : 0 < u) (hp : p ≤ (k*u)^(64*k)) :
    16*p^2*(2*p^2*k^2)^(72*k) ≤ (k^3*u*p)^(2*(72*k)) := by
  have hk₀ : 0 < k := by omega
  have hku := Nat.le_mul_of_pos_right k hu
  apply self_bound (R := (k*u)^2)
  · calc
      _ ≤ k*u*((k*u)^(64*k))^2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hp _)
      _ = (k*u)^(1+64*k*2) := by rw [pow_add,pow_one,pow_mul (k*u) (64*k)]
      _ ≤ (k*u)^(2*(72*k)) := Nat.pow_le_pow_right (by positivity) (by omega)
      _ = _ := pow_mul _ _ _
  · calc
      _ = 2*(k^4*u^2*p^2) := by ring
      _ ≤ k^2*(k^4*u^2*p^2) := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring

end Erdos749.Mixed
