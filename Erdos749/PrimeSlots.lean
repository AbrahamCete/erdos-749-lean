import Erdos749.CubeCompact
import Mathlib.NumberTheory.Chebyshev

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Cube

variable {Q n i j x y : ℕ}

/-!
Enough primes for adjacent pairs of large disjoint pools. We only need
a coarse polynomial estimate; the elementary Chebyshev bound suffices.
-/

lemma many_primes (h : 4096 ≤ Q) : Q^61 ≤ Nat.primeCounting (Q^64) := by
  have hn : (4096:ℝ) ≤ Q := by exact_mod_cast h
  have hp : (1:ℝ) < Q := by linarith
  have hp' : (0:ℝ) < Q := by linarith
  have hQ : (1:ℝ) ≤ (Q:ℝ)^64 := one_le_pow₀ hp.le
  have hl : log ((Q:ℝ)^64) ≤ 64*Q := by
    rw [log_pow]
    push_cast
    linarith [log_le_sub_one_of_pos hp']
  have hu : log ((Q:ℝ)^64+1) ≤ 1+64*Q := by
    refine (log_le_log (by positivity) (show (Q:ℝ)^64+1 ≤ 2*(Q:ℝ)^64 by linarith)).trans ?_
    rw [log_mul (by norm_num) (by positivity)]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : (Q:ℝ)^61 * (64*Q) + (1+64*Q) ≤ (Q:ℝ)^64/2 := by
    have h₁ : 1+64*(Q:ℝ) ≤ 65*(Q:ℝ)^62 := by
      have hh := pow_le_pow_right₀ hp.le (by decide : 1 ≤ 62)
      rw [pow_one] at hh
      linarith
    have h₂ : (258:ℝ) ≤ (Q:ℝ)^2 := by nlinarith
    have hh := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (Q:ℝ)^62 by positivity)
    linarith only [h₁,hh]
  have hh := Chebyshev.pi_ge (Q^64)
  rw [Nat.cast_pow] at hh
  have hs : (0:ℝ) < log ((Q:ℝ)^64) := log_pos (one_lt_pow₀ hp (by decide))
  have hk : (Q:ℝ)^61 ≤ (↑(Nat.primeCounting (Q^64)):ℝ) := by
    refine LE.le.trans ?_ hh
    rw [le_div_iff₀ hs]
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ (Q:ℝ)^61 by positivity),
      hu,he,mul_le_mul_of_nonneg_left log_two_lb (show 0 ≤ (Q:ℝ)^64 by positivity)]
  exact_mod_cast hk

def band (Q : ℕ) := Ico (Q^60) (Q^60+Q^59)
def slots (Q : ℕ) := (band Q).image (Nat.nth Nat.Prime)

lemma band_upper (i : ℕ) (h : i ∈ band Q) : i < (Q+1)^60 := by
  have hh : Q^60+Q^59 ≤ (Q+1)^60 := by
    rw [pow_succ Q 59,pow_succ (Q+1) 59]
    exact (show Q^59*Q+Q^59 = Q^59*(Q+1) by ring).trans_le
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ Q) 59))
  exact (mem_Ico.mp h).2.trans_le hh

lemma card_slots (Q : ℕ) : (slots Q).card = Q^59 := by
  rw [slots,card_image_of_injective _ (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective]
  simp [band]

lemma slot_bounds (hq : 4096 ≤ Q) (hx : x ∈ slots Q) :
    Nat.Prime x ∧ Q^60 ≤ x ∧ x ≤ Q^64 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hi' := mem_Ico.mp hi
  refine ⟨Nat.prime_nth_prime _,hi'.1.trans (by have := Nat.add_two_le_nth_prime i; omega),?_⟩
  have hl : i < Nat.primeCounting (Q^64) := by
    refine hi'.2.trans_le (LE.le.trans ?_ (many_primes hq))
    calc
      _ ≤ Q^60 + Q^60 := Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) (by decide)) _
      _ ≤ Q^61 := by
        rw [← two_mul,pow_succ' Q 60]
        exact Nat.mul_le_mul_right _ (by omega)
  exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (p := Nat.Prime) (n := Q^64+1) hl)

lemma slot_separate {T : ℕ} (h : Q < T) (hx : x ∈ slots Q) (hy : x ∈ slots T) : False := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,he⟩ := mem_image.mp hy
  have hh := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective he
  subst j
  exact (band_upper i hi).not_ge ((Nat.pow_le_pow_left h _).trans (mem_Ico.mp hj).1)

end Erdos749.Cube
