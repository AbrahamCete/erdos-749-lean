import Erdos749.HarmonicTowerExponent
import Erdos749.CascadeExponent

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.HarmonicTower

/-! The leading coefficient of the loss in this family is at most
(1−log 2)/4. All comparisons are elementary one-sided inequalities. -/

variable {m g : ℕ}

lemma slope (m : ℕ) (hg : 1 ≤ g) :
    1/2 - ((1-harmonic m)/4+1/(32*g:ℝ))/g < exponent m g := by
  have hh : (0:ℝ) < g := by exact_mod_cast hg
  have hu : (0:ℝ) < 8*g*(1-harmonic m)+1 := by
    have := sub_pos.mpr (harmonic_lt m)
    positivity
  rw [exponent,lt_div_iff₀ (load_pos m g)]
  unfold load
  field_simp
  linarith only [sq_pos_of_pos hu]

theorem explicit (hm : 1 ≤ m) (hg : 2^m ≤ g) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2*g) ∧
      ∀ᶠ N : ℕ in atTop,
        (N:ℝ)^(1/2 - ((1-log 2)/4+1/(8*m:ℝ)+1/(32*g:ℝ))/g) ≤
          ((Erdos749.box A N).card : ℝ) := by
  have hh : (0:ℝ) < m := by exact_mod_cast hm
  have hx : 1 ≤ g := le_trans (Nat.one_le_pow _ _ (by decide)) hg
  apply power_growth hm hg
  apply lt_of_le_of_lt _ (slope m hx)
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he : (1:ℝ)/(2*m) = 4*(1/(8*m:ℝ)) := by field_simp; norm_num
  linarith only [log_le hm,he]

/-- Every constant strictly above (1−log 2)/4 works for all sufficiently
large g. The set may depend on the fixed integer g. -/
theorem asymptotic {c : ℝ} (hc : (1-log 2)/4 < c) :
    ∀ᶠ g : ℕ in atTop, ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2*g) ∧
      ∀ᶠ N : ℕ in atTop, (N:ℝ)^(1/2-c/g) ≤ ((Erdos749.box A N).card : ℝ) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(c-(1-log 2)/4))
  have hm₀ : (0:ℝ) < m := lt_trans (one_div_pos.mpr (sub_pos.mpr hc)) hm
  have hm₁ : 1 ≤ m := by exact_mod_cast hm₀
  rw [div_lt_iff₀ (sub_pos.mpr hc)] at hm
  have hb : (1:ℝ)/m < c-(1-log 2)/4 := by rw [div_lt_iff₀ hm₀]; linarith
  filter_upwards [eventually_ge_atTop (2^m)] with g hg
  have hmg : (m:ℝ) ≤ g := by exact_mod_cast Nat.lt_two_pow_self.le.trans hg
  have hg₀ := hm₀.trans_le hmg
  apply power_growth hm₁ hg
  apply lt_trans _ (slope m (by exact_mod_cast hg₀))
  apply sub_lt_sub_left
  apply (div_lt_div_iff_of_pos_right hg₀).mpr
  have he : (1:ℝ)/(2*m) = (1/m)/2 := by field_simp
  have hf : (1:ℝ)/(32*g) = (1/g)/32 := by field_simp
  linarith only [log_le hm₁,one_div_le_one_div_of_le hm₀ hmg,he,hf,hb,one_div_pos.mpr hm₀]

theorem three (g) :
    exponent 3 g = 120*(g:ℝ)^2/(240*g^2+46*g+15) := by
  norm_num [exponent,load,harmonic,partialSum]
  field_simp
  ring

theorem beats_cascade (hg : 8 ≤ g) : Cascade.exponent g < exponent 3 g := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hg
  rw [three,Cascade.exponent]
  push_cast
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

theorem cap_sixteen :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 16) ∧
      ∀ᶠ N : ℕ in atTop,
        (N:ℝ)^(48783586/100000000:ℝ) ≤ ((Erdos749.box A N).card : ℝ) :=
  power_growth (m := 3) (g := 8) (by decide) (by decide) (by rw [three]; norm_num)

end Erdos749.HarmonicTower
