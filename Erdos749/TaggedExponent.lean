import Erdos749.TaggedGrowth

open Finset Real Filter AdditiveCombinatorics
open scoped Classical
noncomputable section
namespace Erdos749.Tagged

/-! A closed-form admissible exponent for every g ≥ 2. First choose
the slope of the log-resolution alphabet; rounding the prime exponent
down by a constant purchases the slack needed for simultaneous deletion. -/

def exponent (g : ℕ) := √((g:ℝ)*(4*g+1))/(4*g+2)

def slope (g : ℕ) := 4*g+1
def root (g : ℕ) := √((g:ℝ)*slope g)

variable {g : ℕ}

lemma root_sq (g : ℕ) : (root g)^2 = (g:ℝ)*slope g := Real.sq_sqrt (by positivity)
lemma root_nonneg (g : ℕ) : 0 ≤ root g := Real.sqrt_nonneg _
lemma slope_eq (g : ℕ) : (slope g:ℝ) = 4*(g:ℝ)+1 := by simp [slope]

lemma root_large (hg : 2 ≤ g) : (2:ℝ)*g < root g := by
  have hw := root_sq g
  rw [slope_eq] at hw
  nlinarith [root_nonneg g,show (2:ℝ) ≤ g by exact_mod_cast hg]

lemma root_room (g : ℕ) : 2*root g < slope g := by
  have hw := root_sq g
  rw [slope_eq] at hw ⊢
  nlinarith [Nat.cast_nonneg (α := ℝ) g]

lemma root_first (g : ℕ) : root g * (2*(slope g:ℝ)+1) ≤ (slope g:ℝ)^2 := by
  have hh : (g:ℝ)*(2*(slope g:ℝ)+1)^2 ≤ (slope g:ℝ)^3 := by
    rw [slope_eq]
    linarith [Nat.cast_nonneg (α := ℝ) g]
  have hw : (root g * (2*(slope g:ℝ)+1))^2 ≤ ((slope g:ℝ)^2)^2 := by
    rw [mul_pow,root_sq]
    linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (slope g))]
  nlinarith only [hw,sq_nonneg (slope g:ℝ)]

lemma exponent_eq (g : ℕ) : exponent g = root g/((slope g:ℝ)+1) := by
  unfold exponent root
  rw [slope_eq]
  ring_nf

theorem beats_ratio (hg : 2 ≤ g) : (g:ℝ)/(2*g+1) < exponent g := by
  rw [exponent_eq,slope_eq]
  have he : (g:ℝ)/(2*g+1) = (2*g:ℝ)/(4*g+1+1) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [he]
  exact div_lt_div_of_pos_right (root_large hg) (by positivity)

theorem below_half (g : ℕ) : exponent g < 1/2 := by
  rw [exponent_eq,div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith [root_room g]

lemma choose_rate (hg : 2 ≤ g) {α : ℝ} (ha : α < exponent g) :
    ∃ s : Scheme, s.g = g ∧ s.Rate α := by
  rw [exponent_eq,lt_div_iff₀ (by positivity)] at ha
  have hd := sub_pos.mpr ha
  obtain ⟨t,ht⟩ := exists_nat_gt
    (max (8*(slope g:ℝ)+5) ((8*(slope g:ℝ)+3+5*α)/(root g-α*(slope g+1:ℝ))))
  obtain ⟨ht₁,ht₂⟩ := max_lt_iff.mp ht
  rw [div_lt_iff₀ hd] at ht₂
  have hp : (0:ℝ) < t := by linarith [Nat.cast_nonneg (α := ℝ) (slope g)]
  have hp' : 0 < t := by exact_mod_cast hp
  have hr : 1 ≤ root g := by
    linarith [root_large hg,show (2:ℝ) ≤ g by exact_mod_cast hg]
  have hrt : (t:ℝ) ≤ root g*t := le_mul_of_one_le_left hp.le hr
  let e := ⌊root g*t - 8*(slope g:ℝ)⌋₊
  have he₁ : (e:ℝ) ≤ root g*t-8*(slope g:ℝ) := Nat.floor_le (by linarith)
  have he₂ : root g*t-8*(slope g:ℝ) < e+1 := Nat.lt_floor_add_one _
  have he : (e:ℝ) ≤ root g*t := by linarith [Nat.cast_nonneg (α := ℝ) (slope g)]
  have he' : 4 ≤ e := by exact_mod_cast (show (4:ℝ) ≤ e by linarith)
  have hroom : 2*e < slope g*t := by
    exact_mod_cast (show (2:ℝ)*e < (slope g:ℝ)*t by
      linarith only [he,mul_lt_mul_of_pos_right (root_room g) hp])
  have hfirst : e*(2*(slope g*t)+t) ≤ (slope g*t)^2 := by
    have hh : (e:ℝ)*(2*((slope g:ℝ)*t)+t) ≤ ((slope g:ℝ)*t)^2 := by
      apply le_trans (mul_le_mul_of_nonneg_right he (by positivity))
      linarith only [mul_le_mul_of_nonneg_right (root_first g) (sq_nonneg (t:ℝ))]
    exact_mod_cast hh
  have hsecond : e^2+8*(slope g*t) ≤ g*(slope g*t)*t := by
    have he₃ : (t:ℝ) ≤ root g*t+e := by linarith [Nat.cast_nonneg (α := ℝ) e]
    have hx : 8*(slope g:ℝ) ≤ root g*t-e := by linarith only [he₁]
    have hh : (e:ℝ)^2 + 8*((slope g:ℝ)*t) ≤ (g:ℝ)*(slope g*t)*t := by
      linarith only [mul_le_mul hx he₃ hp.le (by positivity : 0 ≤ root g*t-e),
        congrArg (· * (t:ℝ)^2) (root_sq g)]
    exact_mod_cast hh
  refine ⟨⟨g,slope g*t,t,e,hg,hroom,hp',he',hfirst,hsecond⟩,rfl,?_⟩
  dsimp only [Scheme.Rate]
  push_cast
  linarith only [ht₂,he₂]

/-- One infinite sequence, bounded ordered representations on every
sum, and the prescribed prefix growth at every sufficiently large N. -/
theorem power_growth (hg : 2 ≤ g) {α : ℝ} (ha : α < exponent g) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ n, sumRep A n ≤ 2*g) ∧
      ∀ᶠ N : ℕ in atTop, (N:ℝ)^α ≤ ((box A N).card : ℝ) := by
  obtain ⟨s,rfl,hr⟩ := choose_rate hg ha
  exact s.growth hr

end Erdos749.Tagged
