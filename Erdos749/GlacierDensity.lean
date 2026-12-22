import Erdos749.GlacierRange

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Glacier
open Width Packets Torrent

variable {a b c d e h i j k l m n p q r s t u v w x y z C D U V X Y K L M N R T W H : ℕ}
variable {A : Set ℕ} {F G S : Finset ℕ} {B δ η : ℝ}

variable {α : ℝ}

/-- The factor on the right is the reciprocal of the requested aperture
times an annulus parameter times the clique order minus one. The loss is
independent of the alphabet R and separation W. -/
def Required (A : Set ℕ) (α : ℝ) :=
  ∃ (V : ℕ) (c : ℝ), 0 < V ∧ 0 < c ∧
    ∀ᶠ L : ℕ in atTop, ∀ s a b K : ℕ, 1 ≤ s →
      (s:ℝ) * (a+b+K:ℕ) ≤ α * log (L:ℝ) →
      ∀ R W q : ℕ, 1 ≤ q →
        c * K * log (L:ℝ) ≤
          s * L * q * (sites A (V*L) s R W a b K q).lowerDensity

theorem necessity (hu : 0 < u) (he : 0 < η) (hr : Reservoir A B α u η) :
    Required A α := by
  let r := B^2+1
  have hp : 0 < r := by unfold r; positivity
  refine ⟨2*u,η/(4*r*u),by positivity,by positivity,?_⟩
  filter_upwards [hr,eventually_ge_atTop 1] with L hL hl s a b K hs ht R W q hq
  let X := sites A (2*u*L) s R W a b K q
  have hw := log_nonneg (by exact_mod_cast hl : (1:ℝ) ≤ L)
  have he' : η * log (L:ℝ) * K ≤ s*r * (2*(↑(2*u*L*q:ℕ):ℝ)) * X.lowerDensity := by
    refine density_bill (by positivity) (by positivity) (by positivity) ?_
    filter_upwards [eventually_ge_atTop ((factors s R W)^2 * (u*q*L))] with H hH
    obtain ⟨hm,hss,h₀,hg⟩ := large_probe hs hu hq hl hH
    let F := box (suffix A (q*H)) (u*(q*H)*L)
    have hh := hL _ hm _ hss h₀ _ _ _ (fringe F a b) _ _
      (separated_rule s R W) hs (fringe_size F a b) ht hg
    exact (regional hq hh).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
        (Nat.cast_nonneg _)) (preCount_nn _ _))
  change η / (4*r*u) * K * log (L:ℝ) ≤ s * L * q * X.lowerDensity
  push_cast at he'
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [he']

theorem density (hc : GlobalCap A B) (ha : 0 ≤ α) (hg : α < 2*(A+A).lowerDensity/π) :
    Required A α := by
  obtain ⟨u,hu,η,hη,hh⟩ := generic hc ha hg
  exact necessity hu hη hh

theorem nine_density (hc : ∀ᶠ n in atTop, sumRep A n ≤ 9)
    (hg : 4999/5000 ≤ (A+A).lowerDensity) : Required A (5/2/π) := by
  obtain ⟨u,hu,η,hη,hh⟩ := nine_rate hc hg
  exact necessity hu hη hh

theorem nine_ceiling (hc : ∀ᶠ n in atTop, sumRep A n ≤ 9)
    (h : ¬Required A (5/2/π)) : (A+A).lowerDensity < 4999/5000 :=
  lt_of_not_ge fun hg => h (nine_density hc hg)

theorem sparse (hc : ∀ᶠ n in atTop, (sumRep A n:ℝ) ≤ B)
    (h : ∀ V : ℕ, 0 < V → ∃ s R W a b K q : ℕ, 1 ≤ s ∧ 1 ≤ K ∧ 1 ≤ q ∧
      ∀ M : ℕ, (sites A (V*M) s R W a b K q).lowerDensity = 0) :
    (A+A).lowerDensity = 0 := by
  obtain ⟨D,hD⟩ := global_of_eventual hc
  by_contra hn
  have hp := (lower_nn _).lt_of_ne (Ne.symm hn)
  obtain ⟨α,hα,hg⟩ := exists_between (by positivity : 0 < 2*(A+A).lowerDensity/π)
  obtain ⟨V,c,hV,hc',hh⟩ := density hD hα.le hg
  obtain ⟨s,R,W,a,b,K,q,hs,hK,hq,hw⟩ := h V hV
  obtain ⟨L,hL,h₁,h₂⟩ := (hh.and ((eventually_gt_atTop 1).and
    (late.eventually_ge_atTop ((s:ℝ) * (a+b+K:ℕ) / α)))).exists
  have he := hL s a b K hs ((div_le_iff₀' hα).mp h₂) R W q hq
  have ht := log_pos (by exact_mod_cast h₁ : (1:ℝ)<L)
  rw [hw L,mul_zero] at he
  exact (not_lt_of_ge he) (by positivity)

end Erdos749.Glacier
