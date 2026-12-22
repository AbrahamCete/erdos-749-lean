import Erdos749.AtollBlueprint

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

variable {P : Finset ℕ} (e : Register t n) {I : Layout n}

lemma cost_double (u : Fin n → ℕ) (h : ∀ i, census I i = 2*u i) :
    2*k*cost e (census I) = 4*k*cost e u := by
  rw [cost,cost,mul_sum,mul_sum]
  exact sum_congr rfl fun i _ => by rw [h];ring

theorem plan_of (ht : 0 < t) (hd : ∀ p ∈ P, p ∣ t) (h : Large k P)
    (hl : (r:ℝ) ≤ mass P) (hu : mass P ≤ r+1) (hr : 16*k^2+2 ≤ r) :
    ∃ J I O, Plan k t r e J I O := by
  obtain ⟨hl',hu'⟩ := both e ht hd h hl hu hr
  obtain ⟨J,hJ,hc⟩ := census_primes e ht hd h
  obtain ⟨I,hi⟩ := census_extra (fun i => r-count e P i)
  obtain ⟨O,ho⟩ := census_extra (fun i => count e P i-r)
  refine ⟨J,I,O,hJ,?_,by rw [cost_double e _ hi];exact hl',
    by rw [cost_double e _ ho];exact hu'⟩
  ext i
  rw [census_append,census_append,hc,hi,ho,census_uniform]
  omega

theorem plan (hr : 16*k^2+2 ≤ r) :
    ∃ t n, ∃ e : Register t n, 0 < t ∧ k ≤ t ∧ ∃ J I O, Plan k t r e J I O := by
  obtain ⟨P,hP,hl,hu⟩ := budget k r
  let t := ∏ p ∈ P, p
  let e := (Fintype.equivFin (↑t.divisors : Type)).symm
  have ht : 0 < t := prod_pos fun p hp => (hP p hp).1.pos
  have hd : ∀ p ∈ P, p ∣ t := fun p hp => dvd_prod_of_mem _ hp
  rcases P.eq_empty_or_nonempty with h|⟨p,hp⟩
  · rw [h,mass,sum_empty] at hl
    have hh : r ≤ 0 := by exact_mod_cast hl
    omega
  · exact ⟨t,_,e,ht,(hP _ hp).2.trans (Nat.le_of_dvd ht (hd _ hp)),
      plan_of e ht hd hP hl hu hr⟩

lemma period_lb (hm : 0 < m) (ht : 0 < t) : (3^m)^t ≤ period m t := by
  have he : (3^m)^t < 3^(m*(2*t)) := by
    rw [←pow_mul]
    exact Nat.pow_lt_pow_right (by decide : 1 < 3)
      (Nat.mul_lt_mul_of_pos_left (by omega) hm)
  unfold period;omega

lemma span (ht : 0 < t) (hm : 0 < m)
    (h : 2*k*cost e (census I) ≤ t*r) :
    (girth ((wheel ht e).radix m) I)^k ≤ (sheet m t)^r := by
  have hf := wheel_fine (k := 0) e ht (by simpa)
  have he (i : Fin n) : (wheel ht e).radix m i ≤ (3^m)^(4*weight e i) := by
    have hh := (panel_bounds (active e ht i) hm).2
    rw [←show (wheel ht e).part i = panel (e i).val from rfl,← (wheel ht e).radix_cast hf hm] at hh
    exact_mod_cast hh
  have hu : girth ((wheel ht e).radix m) I ≤ (3^m)^(4*cost e (census I)) := by
    rw [girth,Reef.volume,cost,mul_sum,←prod_pow_eq_pow_sum]
    exact prod_le_prod fun i _ => (Nat.pow_le_pow_left (he i) (census I i)).trans_eq
      (by rw [←pow_mul,mul_assoc])
  apply le_trans (Nat.pow_le_pow_left hu k)
  rw [sheet,←pow_two]
  apply le_trans _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left (period_lb hm ht) 2) r)
  rw [←pow_mul (3^m),←pow_mul ((3^m)^t),←pow_mul (3^m)]
  apply Nat.pow_le_pow_right (by positivity)
  exact (show 4*cost e (census I)*k = 2*(2*k*cost e (census I)) by ring).trans_le
    ((Nat.mul_le_mul_left _ h).trans_eq (by ring))

end Erdos749.Atoll
