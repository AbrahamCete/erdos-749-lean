import Erdos749.BranchInnovation

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Projection

variable {F G : Finset ℕ} {p q a b k s D T : ℕ}

variable {L : Finset ℕ} {R n r : ℕ} {Z : ℕ → Finset ℕ} {E M θ ε δ : ℝ}

/-!
A run of good approximate affine covers makes the final level small.
Consequently every bounded-representation set of positive lower sumset
density needs macroscopic innovations in every long enough window.
-/

theorem avoids_window (L : Finset ℕ) (R : ℕ) (ht : 1 < θ) (he : 0 < ε)
    (hc : ∀ n, Cap (Z n) k) {B : ℝ} (hb : 1 ≤ B)
    (hz : ∀ n : ℕ, ((Z n).card:ℝ) ≤ B*θ^n) :
    ∃ (r : ℕ) (δ : ℝ), 0 < r ∧ 0 < δ ∧
      ∀ n ≥ r, (∀ j, n-r ≤ j → j < n → Step Z L R (δ*θ^(j+1)) j) →
        ((Z n).card:ℝ) < ε*θ^n := by
  have hb' : 0 < B := by linarith
  have ht' : 0 < θ := by linarith
  obtain ⟨r,d,hr,hd,hw⟩ := finite_window L R k ht (show 0 < ε/2/B by positivity)
  refine ⟨r,d*B,hr,by positivity,?_⟩
  intro n hn hs
  have hw' : Window Z L R θ d (B*θ^n) n r := by
    refine ⟨hn,(pow_le_pow_right₀ ht.le hn).trans (le_mul_of_one_le_left (by positivity) hb),
      fun j hj hj' => past_bound ht le_rfl (fun i _ => hz i) hj (hj'.trans hn),?_⟩
    intro j hj hj'
    refine (hs j hj hj').mono ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ht.le (by omega)) hb'.le) hd.le
  refine (hw hw' _ Subset.rfl (hc n)).trans_lt ?_
  rw [← mul_assoc,div_mul_cancel₀ _ hb'.ne']
  exact mul_lt_mul_of_pos_right (half_lt_self he) (by positivity)

variable {A : Set ℕ} {C : ℝ}

lemma root_rate (hp : 1 < p) : 1 < √(p:ℝ) := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hp'

lemma root_level (p n : ℕ) : (√(p:ℝ)^n)^2 = ↑(p^n) := by
  rw [← pow_mul,mul_comm n,pow_mul,sq_sqrt (by positivity),Nat.cast_pow]

lemma levels_bound (p : ℕ) (hc : GlobalCap A C) (n : ℕ) :
    ((levels A p n).card:ℝ) ≤ (1+√(2*C))*√(p:ℝ)^n := by
  have hp := hc.nn
  refine (show ((levels A p n).card:ℝ) ≤ √(2*C)*√(p:ℝ)^n from ?_).trans ?_
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity),root_level]
    exact preCount_sq hc _
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem syndetic_innovation (L : Finset ℕ) (R : ℕ) (hp : 1 < p)
    (h : ((Nat.cast (R := ℝ) ∘ sumRep A) ≪ (fun _ => (1:ℝ))))
    (hd : 0 < (A+A).lowerDensity) :
    ∃ (r : ℕ) (δ : ℝ), 0 < r ∧ 0 < δ ∧ ∀ᶠ n in atTop,
      ∃ j, n-r ≤ j ∧ j < n ∧ ¬ Step (levels A p) L R (δ*√(p:ℝ)^(j+1)) j := by
  have hg := (positive_iff_growth h).mp hd
  obtain ⟨C,k,hc,hC⟩ := actual_cap h
  obtain ⟨r,δ,hr,hδ,hh⟩ := avoids_window L R (root_rate hp)
    (half_pos hg) (fun _ => cap_boxes hc hC _) (le_add_of_nonneg_right (sqrt_nonneg _))
    (levels_bound p hc)
  refine ⟨r,δ,hr,hδ,?_⟩
  have hl := growth_eventual (half_lt_self hg)
  filter_upwards [eventually_ge_atTop r,(tendsto_pow_atTop_atTop_of_one_lt hp).eventually hl]
    with n hn hu
  by_contra! hf
  have ht : √(↑(p^n):ℝ) = √(p:ℝ)^n := by
    rw [← root_level,Real.sqrt_sq (by positivity)]
  rw [ht] at hu
  exact (hh n hn hf).not_ge hu

theorem affine_subpower (L : Finset ℕ) (R : ℕ) (hp : 1 < p)
    (h : ((Nat.cast (R := ℝ) ∘ sumRep A) ≪ (fun _ => (1:ℝ)))) {u : ℕ} (hu : 0 < u) :
    ∃ δ : ℝ, 0 < δ ∧
      ((∀ᶠ j in atTop, Step (levels A p) L R (δ*(levels A p (j+1)).card) j) →
        ∃ K : ℕ, ∀ n, (box A n).card ^ u ≤ K*n) := by
  obtain ⟨C,k,hc,hC⟩ := actual_cap h
  obtain ⟨δ,hd,hw⟩ := relative_power L R k hu hp
  refine ⟨δ,hd,?_⟩
  intro hs
  obtain ⟨B,hb⟩ := hw (levels A p) (fun _ => cap_boxes hc hC _) hs
  exact level_interpolation hp hu hb

end Erdos749.Projection
