import Erdos749.CoupledInstantiate

open Finset Real Filter AdditiveCombinatorics Erdos749.Tagged
open scoped Classical
noncomputable section
namespace Erdos749.Coupled

/-! A two-prime lower exponent, strictly stronger than the one-tag
construction. The cap is global and the growth is on every late
prefix of one set, not just along a sequence of scales. -/

def exponent (g : ℕ) : ℝ := ((major g:ℝ)+minor g)/((headBits g:ℝ)+tailBits g)

variable {g : ℕ}

lemma bits_pos (g : ℕ) : 0 < (headBits g:ℝ)+tailBits g := by
  unfold headBits tailBits z y x
  positivity

theorem formula (g : ℕ) :
    exponent g = (x g:ℝ)^2/((x g+6:ℝ)*(2*x g+6)) + 6/(2*x g+15:ℝ) := by
  unfold exponent major minor headBits tailBits z y
  push_cast
  field_simp

theorem beats_simple (hg : 2 ≤ g) : (1:ℝ)/2 - 1/(8*g+4) < exponent g := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hg
  rw [exponent,lt_div_iff₀ (bits_pos _)]
  unfold major minor headBits tailBits z y x
  push_cast
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

theorem beats_tagged (hg : 2 ≤ g) : Tagged.exponent g < exponent g := by
  apply lt_trans _ (beats_simple hg)
  unfold Tagged.exponent
  rw [div_lt_iff₀ (by positivity)]
  have he : ((1:ℝ)/2 - 1/(8*g+4))*(4*g+2) = 2*g + (1:ℝ)/2 := by
    field_simp
    ring
  rw [he,Real.sqrt_lt (by positivity) (by positivity)]
  nlinarith

theorem below_half (g : ℕ) : exponent g < 1/2 := by
  rw [exponent,div_lt_iff₀ (bits_pos g)]
  unfold major minor headBits tailBits z y x
  push_cast
  rw [← sub_pos]
  ring_nf
  positivity

lemma choose_plan (hg : 2 ≤ g) {α : ℝ} (ha : α < exponent g) :
    ∃ P : Plan, P.s.g = g ∧ P.Rate α := by
  rw [exponent,lt_div_iff₀ (bits_pos _)] at ha
  have hd := sub_pos.mpr ha
  obtain ⟨m,hm⟩ := exists_nat_gt
    (max (100:ℝ) ((5*α+7)/((major g:ℝ)+minor g-α*((headBits g:ℝ)+tailBits g))))
  obtain ⟨hm₀,hm₁⟩ := max_lt_iff.mp hm
  obtain ⟨P,hg,he,hh,ht⟩ := head_good hg (m := m) (by exact_mod_cast hm₀.le)
  refine ⟨P,hg,?_⟩
  rw [Plan.Rate,he,hh,ht]
  rw [div_lt_iff₀ hd] at hm₁
  push_cast
  linarith only [hm₁]

/-- Every α below the explicit rational exponent works at cap 2g. -/
theorem power_growth (hg : 2 ≤ g) {α : ℝ} (ha : α < exponent g) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ n, sumRep A n ≤ 2*g) ∧
      ∀ᶠ N : ℕ in atTop, (N:ℝ)^α ≤ ((box A N).card : ℝ) := by
  obtain ⟨P,rfl,hr⟩ := choose_plan hg ha
  exact P.growth hr

theorem uniform_growth (hg : 2 ≤ g) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ n, sumRep A n ≤ 2*g) ∧
      ∀ᶠ N : ℕ in atTop, (N:ℝ)^(1/2-1/(8*g+4):ℝ) ≤ ((box A N).card : ℝ) :=
  power_growth hg (beats_simple hg)

theorem two : exponent 2 = 51041/112840 := by
  norm_num [exponent,major,minor,headBits,tailBits,x,y,z]

theorem beats_root_six : √6-2 < (45233/100000:ℝ) := by
  rw [sub_lt_iff_lt_add,Real.sqrt_lt (by norm_num) (by norm_num)]
  norm_num

theorem cap_four :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ n, sumRep A n ≤ 4) ∧
      ∀ᶠ N : ℕ in atTop, (N:ℝ)^(45233/100000:ℝ) ≤ ((box A N).card : ℝ) :=
  power_growth (g := 2) le_rfl (by rw [two]; norm_num)

end Erdos749.Coupled
