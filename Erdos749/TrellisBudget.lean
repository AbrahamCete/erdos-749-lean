import Erdos749.TrellisPrice

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis


variable {V W : Type} {p : ℕ} {s : Finset V} {f : V → W}

def quota (p : ℕ) (s : Finset V) : ℝ := max ((p : ℝ)^2499) s.card

lemma quota_low : (p : ℝ)^2499 ≤ quota p s := le_max_left ..
lemma quota_size : (s.card : ℝ) ≤ quota p s := le_max_right ..

lemma quota_pos (hp : 0 < p) (s : Finset V) : 0 < quota p s :=
  lt_of_lt_of_le (by positivity) quota_low

/-- Uniform over any desired first group, not just a single translate. -/
def Prefix (p : ℕ) (s : Finset V) (f : V → W) : Prop :=
  ∀ T : Finset W, T.card ≤ p^750 →
    ∑ y ∈ T, loadAt s f y ≤ 2 * quota p s / (p : ℝ)^750

lemma prefix_rare (hp : 1 ≤ p) (hs : ∀ z, (cell s f z).card ≤ p^999) :
    Prefix p s f := by
  intro T hT
  have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : 0 < (p : ℝ) := lt_of_lt_of_le zero_lt_one hp'
  have h : ∑ y ∈ T, loadAt s f y ≤ ∑ _y ∈ T, (p : ℝ)^999 :=
    sum_le_sum fun y _ => by unfold loadAt; exact_mod_cast hs y
  rw [sum_const, nsmul_eq_mul] at h
  have he : (T.card : ℝ) ≤ (p : ℝ)^750 := by exact_mod_cast hT
  refine h.trans ?_
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (p : ℝ)^750 * (p : ℝ)^999 * (p : ℝ)^750 := by gcongr
    _ = (p : ℝ)^2499 := by rw [← pow_add, ← pow_add]
    _ ≤ quota p s := quota_low
    _ ≤ _ := le_mul_of_one_le_left (quota_pos hp s).le (by norm_num)

lemma prefix_common [Fintype W] (hp : 1 ≤ p) (hw : Fintype.card W = p^1500)
    (hs : variance s f ≤ (p : ℝ)^2721) : Prefix p s f := by
  intro T hT
  have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : 0 < (p : ℝ) := lt_of_lt_of_le zero_lt_one hp'
  have he : (T.card : ℝ) ≤ (p : ℝ)^750 := by exact_mod_cast hT
  have h : T.card * variance s f ≤ ((p : ℝ)^1749)^2 := by
    refine le_trans (mul_le_mul he hs (variance_nonneg _ _) (by positivity)) ?_
    rw [← pow_add, ← pow_mul]
    exact pow_le_pow_right₀ hp' (by decide)
  refine (small_prefix s f T (by positivity) h).trans ?_
  rw [hw, Nat.cast_pow, two_mul, add_div]
  apply add_le_add
  · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ (p : ℝ)^750 * quota p s * (p : ℝ)^750 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul he quota_size (Nat.cast_nonneg _) (by positivity)) (by positivity)
      _ = quota p s * (p : ℝ)^1500 := by rw [mul_comm _ (quota p s), mul_assoc, ← pow_add]
  · rw [le_div_iff₀ (by positivity), ← pow_add]
    exact quota_low

end Erdos749.Trellis
