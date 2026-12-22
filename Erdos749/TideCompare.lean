import Erdos749.TideCrest

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise ComplexConjugate
noncomputable section
namespace Erdos749.Tide

variable {a b d i j k l m n N M P D L T K C : ℕ} {A : Set ℕ} {c u v : ℝ}
variable {B ε : ℝ} {Y : Set ℕ}

def gap (A Y : Set ℕ) (N : ℕ) := box ((A+A) \ (Y+Y)) N

lemma energy_eq (A : Set ℕ) (N : ℕ) :
    energy A N = (2*(N : ℝ)+1) * ∑ x, ‖pulse A N x‖^2 := by
  have hh := plancherel (pulse A N)
  simp only [square,norm_pow,← pow_mul,show 2*2=4 from rfl] at hh
  push_cast at hh
  exact hh

lemma debit (h : energy A N ≤ B * (N : ℝ)^2) (hn : 0 < N) (S : Finset ℕ)
    (hs : S ⊆ range N) : ∑ t ∈ S, (sumRep A t : ℝ)^2 ≤ B*N := by
  have hi : Set.InjOn (fun i : ℕ => (i : Loop N)) (S : Set ℕ) := by
    intro i hi j hj he
    have := mem_range.mp (hs hi)
    have := mem_range.mp (hs hj)
    simpa only [ZMod.val_natCast_of_lt (by omega : i < 2*N+1),
      ZMod.val_natCast_of_lt (by omega : j < 2*N+1)] using congrArg ZMod.val he
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (N : ℝ))
  have hz : ∑ t ∈ S, (sumRep A t : ℝ)^2 ≤ ∑ x, ‖pulse A N x‖^2 := by
    apply sum_le_sum_of_injOn _ hi (subset_univ _)
    · intro i hx
      rw [first (mem_range.mp (hs hx)), Complex.norm_natCast]
    · exact fun _ _ _ => sq_nonneg _
  rw [energy_eq] at h
  exact (mul_le_mul (by linarith [Nat.cast_nonneg (α:=ℝ) N] : (N : ℝ) ≤ 2*N+1)
    hz (by positivity) (by positivity)).trans (h.trans_eq (by ring))

lemma breach_eq (A Y : Set ℕ) (N : ℕ) :
    breach A Y N = ∑ n ∈ gap A Y N, sumRep A n := by
  symm
  apply sum_subset
  · intro n hn
    obtain ⟨hl,_,hy⟩ := mem_box.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr hl,hy⟩
  · intro n hn hh
    obtain ⟨hl,hy⟩ := mem_filter.mp hn
    exact Nat.eq_zero_of_not_pos fun h => hh
      (mem_box.mpr ⟨mem_range.mp hl,sumRep_pos.mp h,hy⟩)

theorem cauchy (he : energy A N ≤ B * (N : ℝ)^2) (hn : 0 < N) (Y : Set ℕ) :
    (breach A Y N : ℝ)^2 ≤ (gap A Y N).card * (B*N) := by
  rw [breach_eq, Nat.cast_sum]
  have hb := sum_mul_sq_le_sq_mul_sq (gap A Y N) (fun _ => (1 : ℝ)) (fun t => (sumRep A t : ℝ))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (debit he hn _ (box_range _ _)) (by positivity))

lemma gain_gap (hc : 0 < c) (hk : 0 < k) (he : energy A N ≤ B * (N : ℝ)^2)
    (hn : 0 < N) (hb : 0 < B)
    (hg : ((gap A Y N).card : ℝ) ≤ (c^2 / ((4*(k : ℝ))^2*B)) * N) :
    4*(k : ℝ) * breach A Y N ≤ c*N := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  have hh := (cauchy he hn Y).trans (mul_le_mul_of_nonneg_right hg (by positivity))
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (by field_simp)

end Erdos749.Tide
