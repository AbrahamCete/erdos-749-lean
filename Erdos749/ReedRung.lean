import Erdos749.ReedGrid

/-! Scale control for successive resets. All rates are expressed using
natural logarithms to base two, with no asymptotic constants hidden. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

namespace Power

variable {S : Finset ℕ} {D d h j q : ℕ} {A : Finset ℕ}

lemma period_floor (hd : 1 ≤ d) : 2^(d-1) ≤ period d := by
  have he : 2^(d-1)*2 = 2^d := by rw [← pow_succ,Nat.sub_add_cancel hd]
  have := Nat.one_le_two_pow (n:=d-1)
  unfold period
  omega

lemma length_pos (hs : ∀ i ∈ S, 64 ≤ i) : 0 < length S :=
  prod_pos fun _ hi => period_pos (le_trans (by decide) (hs _ hi))

lemma log_length (hs : ∀ i ∈ S, 64 ≤ i) : load S ≤ 2 * Nat.log 2 (length S) := by
  have hh : ∑ i ∈ S, (i-1) ≤ Nat.log 2 (length S) := by
    rw [Nat.le_log_iff_pow_le (by decide) (length_pos hs).ne',← prod_pow_eq_pow_sum]
    exact prod_le_prod fun i hi => period_floor (le_trans (by decide) (hs i hi))
  refine le_trans ?_ (Nat.mul_le_mul_left 2 hh)
  rw [mul_sum]
  exact sum_le_sum fun i hi => by have := hs i hi; omega

set_option exponentiation.threshold 512 in
lemma peak_estimate (hD : D ≠ 0) :
    (peak (index D))^334 ≤ D^333 := by
  refine le_trans ?_ (Nat.pow_le_pow_left (low hD) 333)
  rw [peak,← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

set_option exponentiation.threshold 512 in
lemma gap_estimate (hD : D ≠ 0) (hh : h ≤ 2^(507*index D)) :
    h^334 ≤ D^169 := by
  refine (Nat.pow_le_pow_left hh 334).trans (le_trans ?_ (Nat.pow_le_pow_left (low hD) 169))
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma precision_small (hj : 2048 ≤ j) : 256 * precision (j+1) ≤ 2^(505*j) :=
  mul (show 256 ≤ 2^8 by decide) (widen (j+1)) (by omega)

lemma grows (hD : D ≠ 0) (hh : h ≤ 2^(507*index D)) :
    h ≤ D ∧ index (D+h) ≤ index D+1 := by
  have he := hh.trans ((Nat.pow_le_pow_right (by decide)
    (show 507*index D ≤ 1002*index D by omega)).trans (low hD))
  refine ⟨he,?_⟩
  have hi : D+h ≤ 2^(1002*(index D+1)+1) := add (high D).le (he.trans (high D).le) le_rfl
  have hu := Nat.log_mono_right (b:=2) hi
  rw [Nat.log_pow (by decide)] at hu
  unfold index at *
  omega

/-- All arithmetic information for resuming the process belongs to the rung. -/
structure Rung (q : ℕ) (S A : Finset ℕ) : Prop where
  start : 2048 ≤ q
  band : q ≤ index (load S)
  large : ∀ d ∈ S, q ≤ d
  prime : ∀ d ∈ S, d.Prime ∨ ∃ e, d = 2^e
  seed : Seed (reserve (load S)) (index (load S)) (chart S) (length S) A (spent S)

structure Fresh (S : Finset ℕ) (h : ℕ) : Prop where
  prime : h.Prime
  outside : h ∉ S
  min : 2^(505*index (load S)) ≤ h
  max : h ≤ 2^(507*index (load S))

namespace Rung
variable (W : Rung q S A)
include W

theorem late : 2048 ≤ index (load S) := W.start.trans W.band

theorem solid : ∀ i ∈ S, 64 ≤ i :=
  fun i hi => le_trans (by decide) (W.start.trans (W.large i hi))

theorem enough : q ≤ load S := by
  have := W.band
  unfold index at this
  have hh : Nat.log 2 (load S) ≤ load S := Nat.log_le_self _ _
  omega

theorem pos : 0 < load S := lt_of_lt_of_le (by have := W.start; omega) W.enough

theorem fresh : ∃ h, Fresh S h := by
  obtain ⟨h,hp,ho,hl,hh⟩ := fresh_prime W.late (high (load S)).le
  exact ⟨h,hp,ho,hl,hh⟩

theorem big (hh : Fresh S h) : q ≤ h := by
  have := W.band
  exact (le_trans (by omega) (Nat.lt_two_pow_self (n:=505*index (load S))).le).trans hh.min

end Rung
end Power

end Erdos749.Reed
