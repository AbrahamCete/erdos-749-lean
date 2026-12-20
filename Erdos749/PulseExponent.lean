import Erdos749.PulseSeed

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Pulse

variable {m g : ℕ} {u α : ℝ}

/-- Tuning a staggered schedule from a real ratio. The large integer
width is chosen once; it is not allowed to vary with the prefix. -/
theorem tuned (hm : 0 < m) (hg : 1 ≤ g) (ho : 2^m ≤ 2*g)
    (hu : 0 ≤ u) (hp : 2 ≤ (1+u)^m) (ha : 0 ≤ α)
    (hα : α < 1/2 - 3*u/(2*g)) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2*g) ∧
      ∀ᶠ N : ℕ in atTop, (N:ℝ)^α ≤ ((Erdos749.box A N).card : ℝ) := by
  have hg' : 0 < (g:ℝ) := by exact_mod_cast hg
  have he : 0 < g - 3*u - 2*α*g := by
    field_simp at hα
    linarith
  obtain ⟨B,hB⟩ := exists_nat_gt (max 16384 ((6*α+26)/(g-3*u-2*α*g)))
  obtain ⟨hb,hk⟩ := max_lt_iff.mp hB
  have hb' : 16384 < B := by exact_mod_cast hb
  have hB' : 0 < (B:ℝ) := by linarith
  have hbg : 16384 ≤ B*g := hb'.le.trans (Nat.le_mul_of_pos_right _ hg)
  let d := ⌊u*B⌋₊+1
  have hd : u*B < d := by simpa [d] using Nat.lt_floor_add_one (u*B)
  have hd' : (d:ℝ) ≤ u*B+1 := by
    simpa [d] using add_le_add_left (Nat.floor_le (by positivity : 0 ≤ u*B)) 1
  have hf : 2*B^m ≤ (B+d)^m := by
    have hh : (1+u)*B ≤ (B:ℝ)+d := by linarith
    have h₀ := pow_le_pow_left₀ (by positivity) hh m
    rw [mul_pow] at h₀
    exact_mod_cast (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (B:ℝ)^m)).trans h₀
  have hs : α*(2*(B:ℝ)*g+6) + (3*d+20) < (B:ℝ)*g := by
    have := (div_lt_iff₀ he).mp hk
    linarith
  have hj : 3*d+21 ≤ B*g := by
    have ht : 3*d+20 < B*g := by
      exact_mod_cast lt_of_le_of_lt (le_add_of_nonneg_left
        (by positivity : 0 ≤ α*(2*(B:ℝ)*g+6))) hs
    omega
  let a := scheme hm (by omega : 0 < B) hf hg ho hbg hj
  obtain ⟨A,hA,hc,h⟩ := a.growth
  refine ⟨A,hA,hc,h α ?_⟩
  change α*((2*(B*g)+2+4:ℕ):ℝ) < ((B*g-(3*d+16+4):ℕ):ℝ)
  rw [Nat.cast_sub (by omega)]
  push_cast
  linarith

def loss (m : ℕ) : ℝ := (2:ℝ)^(1/(m:ℝ)) - 1
def exponent (m g : ℕ) : ℝ := 1/2 - 3*loss m/(2*g)

theorem power_growth (hm : 0 < m) (hg : 1 ≤ g) (ho : 2^m ≤ 2*g)
    (ha : 0 ≤ α) (hα : α < exponent m g) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2*g) ∧
      ∀ᶠ N : ℕ in atTop, (N:ℝ)^α ≤ ((Erdos749.box A N).card : ℝ) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  refine tuned hm hg ho (u := loss m) ?_ ?_ ha hα
  · exact sub_nonneg.mpr (one_le_rpow (by norm_num) (by positivity))
  · rw [loss,add_sub_cancel,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      one_div,inv_mul_cancel₀ hm'.ne',Real.rpow_one]

end Erdos749.Pulse
