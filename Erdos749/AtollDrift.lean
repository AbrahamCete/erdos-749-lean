import Erdos749.AtollWeights

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Atoll
open Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

variable {P : Finset ℕ} (e : Register t n)

lemma first (ht : 0 < t) (hd : ∀ p ∈ P, p ∣ t) :
    average e (fun i => (count e P i:ℝ)) = t*mass P := by
  simp_rw [count_eq]
  rw [avg_sum,mass,mul_sum]
  exact sum_congr rfl fun p hp => one e ht (hd p hp)

lemma pair (ht : 0 < t) (hp : Nat.Prime p) (hj : Nat.Prime j)
    (dp : p ∣ t) (dj : j ∣ t) :
    average e (fun i => indicator e p i * indicator e j i) ≤
      t * ((1/(p:ℝ))*(1/j)) + (if j=p then (t:ℝ)*(1/p) else 0) := by
  by_cases he : j=p
  · subst j
    have hh (i : Fin n) : indicator e p i * indicator e p i = indicator e p i := by
      unfold indicator; split <;> simp
    simp_rw [hh]
    rw [one e ht dp,ite_true]
    exact le_add_of_nonneg_left (by positivity)
  have hc := (Nat.coprime_primes hp hj).mpr (Ne.symm he)
  simp_rw [inter e hc dp dj]
  rw [one e ht (hc.mul_dvd_of_dvd_of_dvd dp dj),ite_eq_right he,add_zero,Nat.cast_mul,
    one_div_mul_one_div]

lemma second (ht : 0 < t) (hd : ∀ p ∈ P, p ∣ t) (h : Large k P) :
    average e (fun i => (count e P i:ℝ)^2) ≤ t*(mass P)^2 + t*mass P := by
  simp_rw [count_eq,pow_two,Finset.sum_mul_sum]
  rw [avg_sum]
  have hi (p) (hp : p ∈ P) :
      average e (fun i => ∑ j ∈ P, indicator e p i * indicator e j i) ≤
        t * ((1/p)*mass P) + t*(1/p) := by
    rw [avg_sum]
    refine le_trans (sum_le_sum (fun j hj => pair e ht (h _ hp).1 (h _ hj).1
      (hd _ hp) (hd _ hj))) ?_
    rw [sum_add_distrib,←mul_sum,←mul_sum,sum_ite_eq' P p,ite_eq_left hp]
    exact le_rfl
  refine le_trans (sum_le_sum hi) ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum,←sum_mul]
  exact le_rfl

lemma variance (ht : 0 < t) (hd : ∀ p ∈ P, p ∣ t) (h : Large k P)
    (hl : (r:ℝ) ≤ mass P) (hu : mass P ≤ r+1) :
    average e (fun i => ((count e P i:ℝ)-r)^2) ≤ t*((r:ℝ)+2) := by
  let c i := (count e P i:ℝ)
  have de : average e (fun i => (c i-r)^2) = average e (fun i => c i^2)
      - 2*r*average e c + t*(r:ℝ)^2 := by
    rw [← total e ht]
    unfold average
    rw [mul_sum,sum_mul,← sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i _;ring
  rw [de,show average e c = _ from first e ht hd]
  refine (add_le_add_left (sub_le_sub_right (second e ht hd h) _) _).trans ?_
  have h1 : (mass P-r)^2 + mass P ≤ (r:ℝ)+2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) t)]

end Erdos749.Atoll
