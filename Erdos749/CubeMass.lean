import Erdos749.CubePattern

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Cube

variable {I : Type} [Fintype I] {P : I → Finset ℕ}

/-!
A summable cost over all possible supports. The inactive pattern has
weight one and each of the fifteen other patterns has weight 1/w.
-/

def toll (i : ℕ) := 1024*(i+1)*(i+2)

lemma toll_big (i : ℕ) : 1 < toll i := by
  unfold toll
  nlinarith

lemma log_two_lb : (1:ℝ)/2 ≤ log 2 := by
  have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at hh
  linarith

lemma toll_sum (n : ℕ) :
    ∑ i : Fin n, (15:ℝ)/toll i < log 2 := by
  have h (m : ℕ) : ∑ i ∈ range m, (15:ℝ)/toll i =
      (15/1024)*(1-1/((m:ℝ)+1)) := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [sum_range_succ,ih,toll]
      push_cast
      rw [show (m:ℝ)+1+1 = m+2 by ring]
      field_simp
      ring
  rw [Fin.sum_univ_eq_sum_range (fun i => (15:ℝ)/toll i),h]
  exact lt_of_lt_of_le (by linarith [show (0:ℝ) < 1/((n:ℝ)+1) by positivity]) log_two_lb

def rate (w : ℕ) (g : Pattern) := ((if g = ∅ then 1 else w:ℕ):ℝ)⁻¹

lemma rate_sum (w : ℕ) : ∑ g : Pattern, rate w g = 1+15/(w:ℝ) := by
  let e : Pattern := ∅
  have hh : ∑ g ∈ univ.erase e, rate w g = 15/(w:ℝ) := by
    have hc : (univ.erase e).card = 15 := by
      rw [card_erase_of_mem (mem_univ _),card_univ]
      decide
    calc
      _ = ∑ _g ∈ univ.erase e, (w:ℝ)⁻¹ := sum_congr rfl fun g hg => by
        have h : g ≠ ∅ := (mem_erase.mp hg).1
        simp [rate,h]
      _ = _ := by rw [sum_const,hc,nsmul_eq_mul,div_eq_mul_inv]; norm_num
  rw [← sum_erase_add _ _ (mem_univ e),hh]
  simp [rate,e,add_comm]

lemma mass_product (w : I → ℕ) :
    ∑ f : I → Pattern, ((loss w f):ℝ)⁻¹ = ∏ i : I, (1+15/(w i:ℝ)) := by
  simp_rw [← rate_sum]
  rw [Fintype.prod_sum (fun i : I => rate (w i))]
  simp [rate,loss,penalty,prod_inv_distrib]

lemma pattern_mass {w : I → ℕ} (h : ∑ i, (15:ℝ)/w i < log 2) :
    ∑ f ∈ univ.erase (fun _ : I => (∅ : Pattern)), ((loss w f):ℝ)⁻¹ < 1 := by
  have he : ∏ i, (1+15/(w i:ℝ)) < 2 := by
    refine (prod_le_prod₀ (fun i _ => by positivity) (g := fun i => exp (15/(w i:ℝ)))
      (fun i _ => by rw [add_comm]; exact add_one_le_exp _)).trans_lt ?_
    rw [← exp_sum]
    exact (exp_lt_exp.mpr h).trans_eq (exp_log (by norm_num))
  rw [sum_erase_eq_sub (mem_univ _),mass_product]
  have hh : loss w (fun _ => ∅) = 1 := by simp [loss,penalty]
  rw [hh,Nat.cast_one,inv_one]
  linarith

end Erdos749.Cube
