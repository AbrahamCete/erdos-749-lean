import Erdos749.PrimeBudget

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Dyadic

open Erdos749.Affine
variable {F S : Finset ℕ} {V : Finset Profile} {u k D R n : ℕ} {ρ : ℝ}

/-!
Optimize the valuation generating function at a moving prime cutoff
D. Taking the Dth power keeps the result an integer inequality.
-/

lemma discount (hd : 0 < D) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ρ^D = (2*D:ℝ)⁻¹ := by
  let ρ := ((2*D:ℝ)⁻¹)^((D:ℝ)⁻¹)
  have he : ρ^D = (2*D:ℝ)⁻¹ := Real.rpow_inv_natCast_pow (by positivity) hd.ne'
  refine ⟨ρ,by unfold ρ; positivity,?_,he⟩
  by_contra! h
  have hh := one_le_pow₀ h (n := D)
  rw [he,one_le_inv₀ (by positivity)] at hh
  have : (1:ℝ) ≤ D := by exact_mod_cast hd
  linarith

lemma low_price (h : 0 < ρ) (hr : ρ < 1) (hd : 0 < D) (he : ρ^D = (2*D:ℝ)⁻¹) :
    Affine.price ρ 1 ≤ 2*D := by
  have hh := one_add_mul_le_pow (show -2 ≤ ρ-1 by linarith) D
  have hv : (1:ℝ) ≤ D := by exact_mod_cast hd
  rw [show 1+(ρ-1) = ρ by ring,he] at hh
  have : (2*D:ℝ)⁻¹ ≤ 1/2 := by rw [← one_div,div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [Affine.price,pow_one,inv_le_iff_one_le_mul₀ (by linarith)]
  linarith

lemma high_price (hd : 0 < D) (he : ρ^D = (2*D:ℝ)⁻¹) : (Affine.price ρ D)^D ≤ 2 := by
  have hv : (1:ℝ) ≤ D := by exact_mod_cast hd
  have hh : (2*D:ℝ)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).mpr (by linarith)
  have hb := one_add_mul_le_pow (show -2 ≤ -(2*D:ℝ)⁻¹ by linarith) D
  have hz : (D:ℝ)*(-(2*D:ℝ)⁻¹) = -(1/2) := by field_simp
  simp only [hz,← sub_eq_add_neg] at hb
  rw [Affine.price,he,inv_pow,inv_le_iff_one_le_mul₀ (by linarith)]
  linarith

end Erdos749.Dyadic
