import Erdos749.CoralDivisors
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B C D L R M N : ℕ}

open Polynomial

def panel (j : ℕ) := (cyclotomic j ℤ).comp (X^2)

theorem panel_bounds (hj : 0 < j) (hm : 0 < m) :
    1 < (panel j).eval ((3:ℤ)^m) ∧ (panel j).eval ((3:ℤ)^m) ≤
      ((3:ℤ)^m)^(4*j.totient) := by
  let q := (3:ℝ)^m
  have hq : 3 ≤ q := by
    simpa [q] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (show 1 ≤ m from hm)
  have he : (((panel j).eval ((3:ℤ)^m) : ℤ) : ℝ) = (cyclotomic j ℝ).eval (q^2) := by
    rw [panel,eval_comp,eval_pow,eval_X]
    have ht := eval_map_apply (p := cyclotomic j ℤ) (Int.castRingHom ℝ) (((3:ℤ)^m)^2)
    rw [map_cyclotomic_int] at ht
    simpa [q] using ht.symm
  have hq' : 1 < q^2-1 := by nlinarith
  have hq'' : 1 < q^2 := by linarith
  have hl := (one_lt_pow₀ hq' (Nat.totient_pos.mpr hj).ne').trans_le
    (sub_one_pow_totient_le_cyclotomic_eval hq'' j)
  have hu := (cyclotomic_eval_le_add_one_pow_totient hq'' j).trans
    (pow_le_pow_left₀ (by positivity) (show q^2+1 ≤ q^4 by nlinarith [sq_nonneg (q^2-1)]) _)
  rw [← he] at hl hu
  rw [← pow_mul] at hu
  unfold q at hu
  exact_mod_cast And.intro hl hu

def wheel (ht : 0 < t) (e : Fin n ≃ (↑t.divisors : Type)) : Pattern (2*t) n where
  pos := by omega
  width i := (e i).val.totient
  part i := panel (e i).val
  law i := (cyclotomic.monic _ _).comp (monic_X_pow _) (by simp)
  span i := by rw [panel,natDegree_comp,natDegree_cyclotomic,natDegree_X_pow,mul_comm]
  all := by
    trans ∏ j ∈ t.divisors, panel j
    · exact (Fintype.prod_equiv e _ (fun j => panel j.val) (by intro i; rfl)).trans
        (prod_finset_coe panel t.divisors)
    unfold panel
    rw [← Polynomial.prod_comp,prod_cyclotomic_eq_X_pow_sub_one ht,sub_comp,pow_comp,
      X_comp,one_comp,← pow_mul]

structure Fine (p : Pattern d n) (k : ℕ) : Prop where
  bounds : ∀ i, ∀ m > 0, 1 < (p.part i).eval ((3:ℤ)^m) ∧
    ((p.part i).eval ((3:ℤ)^m))^k < (3:ℤ)^(m*d)

/-- Arbitrarily small *relative* cuts, independently of the base size. -/
theorem wheel_exists (k : ℕ) : ∃ t n, ∃ p : Pattern (2*t) n, Fine p k := by
  obtain ⟨t,ht,hh⟩ := many (2*k)
  let e := (Fintype.equivFin (↑t.divisors : Type)).symm
  refine ⟨t,_,wheel ht e,⟨?_⟩⟩
  intro i m hm
  obtain ⟨hd,_⟩ := Nat.mem_divisors.mp (e i).property
  have he := Nat.le_of_dvd (Nat.totient_pos.mpr ht) (Nat.totient_dvd_of_dvd hd)
  have hu := panel_bounds (Nat.pos_of_dvd_of_pos hd ht) hm
  refine ⟨hu.1, lt_of_le_of_lt (pow_le_pow_left₀ (by linarith : 0 ≤
    (panel (e i).val).eval ((3:ℤ)^m)) hu.2 k) ?_⟩
  rw [← pow_mul, pow_mul (3:ℤ) m]
  apply pow_lt_pow_right₀ (one_lt_pow₀ (by norm_num) hm.ne')
  have := (Nat.mul_le_mul_left (2*k) he).trans_lt hh
  nlinarith

end Erdos749.Coral
