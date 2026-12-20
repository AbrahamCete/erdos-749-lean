import Erdos749.HarmonicTowerNear
import Erdos749.HarmonicTowerIntegral

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.HarmonicTower

/-! The integer tower yields a clean family of exponents involving
the harmonic sum from m+1 to 2m. -/

variable (m g : ℕ)

def load := 16*(g:ℝ)^2 + 8*g*(1-harmonic m) + 1
def exponent := 8*(g:ℝ)^2 / load m g
def error := (2*m+2:ℝ)*m*g + 8*m + 30

lemma load_pos : 0 < load m g := by
  have := sub_pos.mpr (harmonic_lt m)
  unfold load
  positivity

lemma below_half : exponent m g < 1/2 := by
  rw [exponent,div_lt_iff₀ (load_pos m g)]
  unfold load
  linarith only [mul_nonneg (show (0:ℝ) ≤ g by positivity) (sub_pos.mpr (harmonic_lt m)).le]

namespace Plan
variable (p : Plan)

lemma height : ((p.build.D+4:ℕ):ℝ) ≤
    p.K * (p.m:ℝ) * load p.m p.g + error p.m p.g := by
  change ((p.wide p.m+4:ℕ):ℝ) ≤ _
  rw [wide,pay_top,unit]
  unfold load error
  have ha := real_area p.m (8*p.K)
  push_cast at ha ⊢
  linarith only [mul_le_mul_of_nonneg_right ha (by positivity : (0:ℝ) ≤ p.g)]

lemma count : (p.build.e p.build.m:ℝ) = p.K * (p.m:ℝ) * (8*(p.g:ℝ)^2) := by
  change (p.rate p.m:ℝ) = _
  rw [pay_top,unit]
  push_cast
  ring

end Plan

variable {m g} {α : ℝ}

lemma choose (hm : 1 ≤ m) (hg : 2*m ≤ g) (ha : α < exponent m g) :
    ∃ p : Plan, p.m = m ∧ p.g = g ∧ α*((p.build.D+4:ℕ):ℝ) < p.build.e p.build.m := by
  rw [exponent,lt_div_iff₀ (load_pos m g)] at ha
  have hd : 0 < (m:ℝ)*(8*(g:ℝ)^2-α*load m g) :=
    mul_pos (by exact_mod_cast hm) (sub_pos.mpr ha)
  obtain ⟨K,hK⟩ := exists_nat_gt
    (max (1000*(m+1:ℝ)) (α*error m g/((m:ℝ)*(8*(g:ℝ)^2-α*load m g))))
  obtain ⟨hl,hu⟩ := max_lt_iff.mp hK
  rw [div_lt_iff₀ hd] at hu
  let p : Plan := ⟨m,g,K,hm,hg,by exact_mod_cast hl.le⟩
  refine ⟨p,rfl,rfl,?_⟩
  rw [p.count]
  change α*_ < K*(m:ℝ)*(8*(g:ℝ)^2)
  rcases le_or_gt 0 α with h|h
  · have hh : ((p.build.D+4:ℕ):ℝ) ≤ K*(m:ℝ)*load m g+error m g := p.height
    linarith only [hu,mul_le_mul_of_nonneg_left hh h]
  · exact lt_of_lt_of_le (mul_neg_of_neg_of_pos h (by positivity)) (by positivity)

lemma double (hm : 1 ≤ m) : 2*m ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k h ih => rw [pow_succ]; omega

/-- At every cap 2g, any m with 1 ≤ m and 2^m ≤ g is admissible. -/
theorem power_growth (hm : 1 ≤ m) (hg : 2^m ≤ g) (ha : α < exponent m g) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2*g) ∧
      ∀ᶠ N : ℕ in atTop, (N:ℝ)^α ≤ ((Erdos749.box A N).card : ℝ) := by
  obtain ⟨p,rfl,rfl,hp⟩ := choose hm ((double hm).trans hg) ha
  obtain ⟨A,hA,hc,h⟩ := (p.valid hg).growth
  exact ⟨A,hA,hc,h _ hp⟩

end Erdos749.HarmonicTower
