import Erdos749.GroveTolerance
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise ComplexConjugate
noncomputable section
namespace Erdos749.Tide

variable {a b d i j k l m n N M P D L T K C : ℕ} {A : Set ℕ} {c u v : ℝ}
/-! The transform here is unnormalised. The frequency group need not
have prime order. -/

variable [NeZero P]

lemma transpose (f g : ZMod P → ℂ) :
    ∑ i, ZMod.dft f i * g i = ∑ j, f j * ZMod.dft g j := by
  simp only [ZMod.dft_apply, smul_eq_mul, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [mul_comm i j]; ring

lemma adjoint (f : ZMod P → ℂ) (k : ZMod P) :
    ZMod.dft (fun j => conj (f j)) k = conj (ZMod.dft f (-k)) := by
  simp only [ZMod.dft_apply, smul_eq_mul, map_sum, map_mul, mul_neg,
    neg_neg, AddChar.map_neg_eq_conj]

theorem plancherel (f : ZMod P → ℂ) :
    ∑ j, ‖ZMod.dft f j‖ ^ 2 = (P : ℝ) * ∑ i, ‖f i‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, Complex.ofReal_mul,
    Complex.ofReal_natCast]
  rw [transpose (g := fun j => conj (ZMod.dft f j)), mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [adjoint, ZMod.dft_dft]
  simp only [neg_neg, smul_eq_mul, map_mul, map_natCast]
  ring

def blur (L : ℕ) (f : ZMod P → ℂ) (x : ZMod P) : ℂ :=
  (∑ j ∈ range L, f (x-j)) / L

def kernel (L : ℕ) (k : ZMod P) : ℂ :=
  (∑ j ∈ range L, ZMod.stdAddChar (-k) ^ j) / L

lemma shifted (f : ZMod P → ℂ) (k : ZMod P) (j : ℕ) :
    (∑ x : ZMod P, ZMod.stdAddChar (-(x*k)) * f (x-j)) =
       ZMod.stdAddChar (-k)^j * ZMod.dft f k := by
  rw [ZMod.dft_apply, mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight (j : ZMod P)) _ _ fun x => ?_
  simp only [Equiv.subRight_apply, smul_eq_mul, ← mul_assoc,
    ← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul, nsmul_eq_mul]
  rw [show (j : ZMod P) * -k + -((x-j)*k) = -(x*k) by ring]

lemma transformed (f : ZMod P → ℂ) (k : ZMod P) (L : ℕ) :
    ZMod.dft (blur L f) k = kernel L k * ZMod.dft f k := by
  rw [ZMod.dft_apply]
  simp only [blur, kernel, smul_eq_mul, ← mul_div_assoc, mul_sum, ← sum_div, div_mul_eq_mul_div]
  rw [sum_comm, sum_mul]
  simp only [shifted]

theorem difference (f : ZMod P → ℂ) (M L : ℕ) :
    (P : ℝ) * ∑ x, ‖blur M f x - blur L f x‖^2 =
      ∑ k, ‖kernel M k - kernel L k‖^2 * ‖ZMod.dft f k‖^2 := by
  have he := (plancherel (blur M f - blur L f)).symm
  simp only [map_sub, Pi.sub_apply, transformed, ← sub_mul, norm_mul, mul_pow] at he
  exact he

end Erdos749.Tide
