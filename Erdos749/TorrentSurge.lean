import Erdos749.TorrentArcs

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Torrent
open Width Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D K L M N R T W H : ℕ}
variable {A : Set ℕ} {F G S : Finset ℕ} {B δ η : ℝ}

/-!
Consequence at a fixed aperture followed by a limit of apertures.
The factor i over 2^i is mandatory at arbitrarily small apertures,
even for the targets whose short side has already been repeated often.
-/

lemma frequent_linear (u : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ j : ℕ in atTop, c * j ^ 2 ≤ 4 * B^2 * (j + 2 + ∑ i ∈ range (j+1), u i)) :
    ∃ b > (0:ℝ), ∃ᶠ i : ℕ in atTop, b * i ≤ u i := by
  let b := c / (32 * (B^2+1))
  have hb : 0 < b := by unfold b; positivity
  have he : b * (32 * (B^2 + 1)) = c := div_mul_cancel₀ _ (by positivity)
  refine ⟨b,hb,?_⟩
  by_contra hn
  obtain ⟨n,hn⟩ := eventually_atTop.mp (not_frequently.mp hn)
  let M := ∑ i ∈ range n, |u i|
  have hm : 0 ≤ M := sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨j,hj,hj',hl,hu⟩ := (h.and ((eventually_ge_atTop 2).and
    ((tendsto_natCast_atTop_atTop.eventually_gt_atTop (M/b)).and
      (tendsto_natCast_atTop_atTop.eventually_gt_atTop (2/b))))).exists
  have hj₂ : (2:ℝ) ≤ j := by exact_mod_cast hj'
  have hj₀ : (0:ℝ) < j := by linarith
  rw [div_lt_iff₀' hb] at hl hu
  have hh : ∑ i ∈ range (j+1), u i ≤ (j+1:ℝ) * (2 * b * j) := by
    refine le_trans (sum_le_card_nsmul _ _ (2 * b * j) ?_) (by simp)
    intro i hi
    by_cases h₁ : i < n
    · have h₂ : |u i| ≤ M := single_le_sum (fun i _ => abs_nonneg (u i)) (mem_range.mpr h₁)
      linarith only [h₂,hl,hm,le_abs_self (u i)]
    · have h₂ : (i:ℝ) ≤ j := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hi)
      have := not_le.mp (hn i (le_of_not_gt h₁))
      linarith only [this,mul_le_mul_of_nonneg_left h₂ hb.le,hu]
  have hw : (j:ℝ) + 2 + ∑ i ∈ range (j+1), u i ≤ 5 * b * j^2 := by
    linarith only [hh,hj₂,mul_le_mul_of_nonneg_right hu.le hj₀.le,
      mul_le_mul_of_nonneg_right hj₂ (mul_pos hb hj₀).le]
  have ht := hj.trans (mul_le_mul_of_nonneg_left hw (by positivity))
  linarith only [ht,congrArg (fun x => x * (j:ℝ)^2) he,
    show 0 < b * (j:ℝ)^2 by positivity, show 0 ≤ b * B ^ 2 * (j:ℝ)^2 by positivity]

theorem surge {γ : ℝ} (hc : GlobalCap A B) (hγ : 0 < γ)
    (hg : γ < (A+A).lowerDensity * log 2 / π) :
    ∃ b > (0:ℝ), ∃ᶠ i : ℕ in atTop,
      b * i ≤ (2:ℝ)^i * (packed A γ i).upperDensity := by
  have ht := log_pos (by norm_num : (1:ℝ)<2)
  let α := 2 * γ / log 2
  have ha : α < 2 * (A+A).lowerDensity / π := by
    rw [show α = _ from rfl, div_lt_div_iff₀ ht pi_pos]
    linarith only [(lt_div_iff₀ pi_pos).mp hg]
  obtain ⟨c,hc',h⟩ := arcs hc (by unfold α; positivity : 0 < α) ha
  have he : α * log 2 / 2 = γ := by unfold α; field_simp
  rw [he] at h
  obtain ⟨b,hb,hu⟩ := frequent_linear _ hc' h
  refine ⟨b/2,by positivity,hu.mono fun i hi => ?_⟩
  rw [charge,pow_succ] at hi
  linarith only [hi]

/-- Every angular class can be tested with its *own* scale and witnesses.
A better-than-logarithmic aperture tariff bounds lower natural density. -/
theorem angular_ceiling {γ : ℝ} (hc : GlobalCap A B) (hγ : 0 < γ)
    (h : ∀ b > (0:ℝ), ∀ᶠ i : ℕ in atTop,
      (2:ℝ)^i * (packed A γ i).upperDensity < b * i) :
    (A+A).lowerDensity ≤ γ * π / log 2 := by
  by_contra! hh
  have ht := log_pos (by norm_num : (1:ℝ)<2)
  obtain ⟨b,hb,hb'⟩ := surge hc hγ ((lt_div_iff₀ pi_pos).mpr ((div_lt_iff₀ ht).mp hh))
  obtain ⟨i,hi,hu⟩ := (hb'.and_eventually (h _ hb)).exists
  exact hu.not_ge hi

end Erdos749.Torrent
