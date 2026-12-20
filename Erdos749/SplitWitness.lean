import Erdos749.SplitPrimes
import Erdos749.SplitSurrogate

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Split

/-! The two clocks give two different coherent product intervals. -/

variable {k l p q u v : ℕ} {s t : ℝ} {on : ℕ → Prop}

lemma log_one (hp : 0 < p) (hq : 0 < q)
    (ht : Shear.tag p = Shear.tag q) (he : early on k p = early on k q) :
    p * res on k < q * res on k + p := by
  have hh : (res on k:ℝ) * (log p - log q) < (↑(1:ℕ):ℝ) := by
    have hu := early_upper on k p
    have hv := early_lower on k q
    unfold Shear.frac at hu hv
    rw [ht,he] at hu
    push_cast
    linarith
  simpa using Shear.log_rule hp hq hh

lemma Rate.inject (a : Rate s t) (ha : Tuned on s) (hk : start ≤ k)
    (hp : p ∈ a.pool k) (hq : q ∈ a.pool k)
    (he : ∀ i < k, digit on i p = digit on i q) : p = q := by
  have h₀ := a.good hk
  have hv := early_of_eq on he
  have ht := h₀.common _ hp _ hq
  have hp' := (h₀.prime _ hp).pos
  have hq' := (h₀.prime _ hq).pos
  have := a.roof_lt ha hk
  have := (h₀.size _ hp).2
  have := (h₀.size _ hq).2
  rcases lt_trichotomy p q with hh|hh|hh
  · have := Nat.mul_le_mul_right (res on k) hh
    rw [Nat.succ_mul] at this
    have := log_one hq' hp' ht.symm hv.symm
    omega
  · exact hh
  · have := Nat.mul_le_mul_right (res on k) hh
    rw [Nat.succ_mul] at this
    have := log_one hp' hq' ht hv
    omega

def width (on : ℕ → Prop) (t : ℝ) (k l : ℕ) :=
  2*roof t k*roof t l / res on l

lemma product_close (ha : aligned on l p q u v)
    (hp : 0 < p) (hq : 0 < q) (hu : 0 < u) (hv : 0 < v)
    (hp' : p ≤ roof t k) (hq' : q ≤ roof t l)
    (ht : Shear.tag p = Shear.tag u) (hs : Shear.tag q = Shear.tag v) :
    p*q ≤ u*v + width on t k l := by
  have he : (res on l:ℝ) * (log (↑(p*q):ℝ) - log (↑(u*v):ℝ)) < (↑(2:ℕ):ℝ) := by
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
    have hh : (early on l p:ℝ) + early on l q = early on l u + early on l v :=
      by exact_mod_cast early_pair on ha
    have h₁ := early_upper on l p
    have h₂ := early_upper on l q
    have h₃ := early_lower on l u
    have h₄ := early_lower on l v
    unfold Shear.frac at h₁ h₂ h₃ h₄
    rw [ht] at h₁
    rw [hs] at h₂
    linarith
  have hm := Shear.log_rule (Nat.mul_pos hp hq) (Nat.mul_pos hu hv) he
  have hx : p*q*2 ≤ 2*roof t k*roof t l := by
    rw [mul_comm _ 2,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hp' hq')
  rw [add_comm,← Nat.sub_le_iff_le_add,width,Nat.le_div_iff_mul_le (res_pos _ _),Nat.sub_mul]
  omega

def Active (on : ℕ → Prop) (t : ℝ) (k l : ℕ) :=
  clock on l ≤ 1+bits t k+bits t l

lemma active_iff : Active on t k l ↔ 0 < width on t k l := by
  rw [width,Nat.pos_iff_ne_zero,ne_eq,Nat.div_eq_zero_iff,not_or,not_lt,and_iff_right (res_pos _ _).ne']
  unfold res roof Active
  rw [← pow_succ',← pow_add,Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)]
  omega

lemma Rate.inactive (a : Rate s t) (ha : Tuned on s) (hk : start ≤ k) :
    ¬Active on t k k := not_le.mpr (a.precision ha hk)

end Erdos749.Split
