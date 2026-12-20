import Erdos749.CoinReadout
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.PSeries

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Cubic

/-! Ordinary (noncyclic) convolution. The indexing matters at this
boundary point: an error that tends to zero need not preserve the
single-target moment simplex. -/

abbrev Seq := ℕ → ℝ
def conv (a b : Seq) (n : ℕ) := ∑ p ∈ antidiagonal n, a p.1*b p.2
infixl:72 " ⋆₀ " => conv
def diff (a : Seq) : Seq
  | 0 => a 0
  | n+1 => a (n+1)-a n

variable (a b c : Seq)

lemma via_range (n) : (a ⋆₀ b) n = ∑ i ∈ range (n+1), a i * b (n-i) :=
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * b j) n

lemma mk_mul : PowerSeries.mk (a ⋆₀ b) = PowerSeries.mk a * PowerSeries.mk b := by
  ext n
  simp [PowerSeries.coeff_mul,conv]

lemma conv_comm : a ⋆₀ b = b ⋆₀ a := by
  have he : PowerSeries.mk (a ⋆₀ b) = PowerSeries.mk (b ⋆₀ a) := by
    rw [mk_mul,mk_mul,mul_comm]
  funext n
  simpa using congrArg (PowerSeries.coeff n) he

lemma conv_assoc : a ⋆₀ b ⋆₀ c = a ⋆₀ (b ⋆₀ c) := by
  have he : PowerSeries.mk (a ⋆₀ b ⋆₀ c) = PowerSeries.mk (a ⋆₀ (b ⋆₀ c)) := by
    simp only [mk_mul,mul_assoc]
  funext n
  simpa using congrArg (PowerSeries.coeff n) he

lemma conv_add : a ⋆₀ (b+c) = a ⋆₀ b + a ⋆₀ c := by
  funext n
  simp [conv,mul_add,sum_add_distrib]

lemma conv_scale (r : ℝ) : a ⋆₀ (r • b) = r • (a ⋆₀ b) := by
  funext n
  simp only [conv,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm r]

lemma diff_conv : diff (a ⋆₀ b) = diff a ⋆₀ b := by
  funext n
  cases n with
  | zero => simp [via_range,diff]
  | succ n =>
    rw [diff,conv,conv,conv,Finset.Nat.sum_antidiagonal_succ,Finset.Nat.sum_antidiagonal_succ]
    simp only [diff,sub_mul,sum_sub_distrib]
    ring

lemma diff_right : diff (a ⋆₀ b) = a ⋆₀ diff b := by
  rw [conv_comm,diff_conv,conv_comm]

lemma diff_step (n : ℕ) :
    ((n:ℝ)+1) * diff (a ⋆₀ b) (n+1) =
      ∑ p ∈ antidiagonal n,
        ((((p.1:ℝ)+1)*a (p.1+1)-p.1*a p.1)*b p.2 +
          a p.1*(((p.2:ℝ)+1)*b (p.2+1)-p.2*b p.2) - a p.1*b p.2) := by
  have he : ((n:ℝ)+1)*(a ⋆₀ b) (n+1) =
      (∑ p ∈ antidiagonal (n+1), (p.1:ℝ)*a p.1*b p.2) +
      ∑ p ∈ antidiagonal (n+1), a p.1*((p.2:ℝ)*b p.2) := by
    rw [conv,Finset.mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have h : (p.1:ℝ)+p.2 = n+1 := by exact_mod_cast mem_antidiagonal.mp hp
    rw [← h]
    ring
  rw [diff,mul_sub,he,Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ' (f := fun p => a p.1*((p.2:ℝ)*b p.2))]
  simp only [Nat.cast_zero,zero_mul,mul_zero,zero_add,Nat.cast_add,Nat.cast_one,conv,
    Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  have h : (p.1:ℝ)+p.2 = n := by exact_mod_cast mem_antidiagonal.mp hp
  rw [← h]
  ring

lemma cc : central ⋆₀ central = fun _ => 1 := by
  funext n
  rw [via_range]
  exact raw_sum n

lemma unit_diff : diff ((fun _ => 1) ⋆₀ a) = a := by
  rw [conv_comm]
  funext n
  cases n with
  | zero => simp [via_range,diff]
  | succ n => simp [diff,via_range,sum_range_succ]

end Erdos749.Moment.Cubic
