import Erdos749.ReedAdvance

/-! Consolidation at a genuinely sublinear power of the logarithm.
This interface only refers to subsets of integer periods. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

namespace Power

variable {S A X Y U V : Finset ℕ} {n m h j k q P : ℕ} {ε δ : ℝ}

theorem smaller (h : j ≤ k) : Scale.error k ≤ Scale.error j :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem precise (hε : 0 < ε) : ∃ q : ℕ, 2048 ≤ q ∧ 11 * Scale.error q < ε := by
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (11/ε) (by norm_num : (1:ℝ) < 2)
  refine ⟨r+2048,by omega,?_⟩
  have hh : 11 / ε < 2^(r+2048) :=
    hr.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [Scale.error,← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity),mul_comm]
  exact (div_lt_iff₀ hε).mp hh

lemma near_mono (h : Near n U V δ) (he : δ ≤ ε) : Near n U V ε :=
  h.trans (mul_le_mul_of_nonneg_left he (by positivity))

lemma panel_mono (h : Panel n A δ P) (he : δ ≤ ε) : Panel n A ε P :=
  ⟨h.inside,h.peak,near_mono h.cover he⟩

lemma present (hm : 0 < m) (he : ε < 1) (h : Near m U V ε) : U.Nonempty := by
  by_contra hn
  have hu : blanks m U V = range m := by
    simp [blanks,ways,not_nonempty_iff_eq_empty.mp hn]
  unfold Near at h
  rw [hu,card_range] at h
  exact (mul_lt_of_lt_one_right (Nat.cast_pos.mpr hm) he).not_ge h

lemma projection (T : Tier n m j k A X Y δ) (hm : 0 < m) :
    X.image (fun x => x%n) = A := by
  apply Subset.antisymm
  · intro l hl
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
    exact T.projects x hx
  · intro i hi
    have hu : Scale.error (precision k) < 1 := by
      exact (smaller (show 1 ≤ precision k by unfold precision; omega)).trans_lt
        (by norm_num [Scale.error])
    obtain ⟨u,hu⟩ := present hm hu (T.dense i hi i hi)
    exact mem_image.mpr ⟨_,(mem_filter.mp hu).2,
      (Nat.add_mul_mod_self_left ..).trans (Nat.mod_eq_of_lt (mem_range.mp (T.low.inside hi)))⟩

lemma budget (W : Rung q S A) :
    tolerance (index (load S)) (spent S) ≤ 10 * Scale.error q := by
  unfold tolerance
  linarith [spent_small W.large W.enough,smaller W.band]

set_option exponentiation.threshold 512 in
lemma price_ok (W : Rung q S A) :
    (peak (index (load S)))^334 ≤ (2*Nat.log 2 (length S))^333 :=
  (peak_estimate W.pos.ne').trans (Nat.pow_le_pow_left (log_length W.solid) 333)

/-- The high and low words have different roles. The new settled word
need not project onto the old one; the extended word projects exactly. -/
structure Link (n m h P : ℕ) (A X Y : Finset ℕ) (ε : ℝ) : Prop where
  modulus : m = n * period h
  fresh : h.Prime
  gap : h^334 ≤ (2*Nat.log 2 n)^169
  bigger : n < m
  lift : Panel m X ε P
  mixed : Ceiling m X Y P
  exact_low : X.image (fun x => x % n) = A
  columns : ∀ i ∈ A, ∀ l ∈ A,
    Near (period h) (fibre n (period h) X i) (fibre n (period h) X l) ε

end Power

end Erdos749.Reed
