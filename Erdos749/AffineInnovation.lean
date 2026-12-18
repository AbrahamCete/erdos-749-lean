import Erdos749.RealLines

open Finset Real Filter Module Erdos749.Packets Erdos749.Projection AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Affine

variable {p a b k u r D R H N : ℕ} {S T : Finset ℕ} {θ ε ρ : ℝ}

variable {F G X : Finset ℕ} {m t : ℚ} {M E : ℝ}

variable {Z : ℕ → Finset ℕ} {n : ℕ} {U V : Finset Line}

/-!
Any positive answer to the critical-growth subproblem must innovate at
a macroscopic scale in every sufficiently long window. The conclusion
holds simultaneously against every choice of R real affine images,
including contractions, arbitrary shifts and reflections.
-/

theorem final_level (R : ℕ) (ht : 1 < θ) (he : 0 < ε)
    (hc : ∀ n, Cap (Z n) k) {B : ℝ} (hb : 1 ≤ B)
    (hz : ∀ n : ℕ, ((Z n).card:ℝ) ≤ B*θ^n)
    (hf : ∀ i j, i ≤ j → Z i ⊆ range (p^j)) (hp : 1 < p)
    (ht' : ∀ n : ℕ, √(↑(p^n):ℝ) ≤ θ^n) :
    ∃ (r : ℕ) (δ : ℝ), 0 < r ∧ 0 < δ ∧
      ∀ᶠ n in atTop, (∀ j, n-r ≤ j → j < n → Cover Z R (δ*θ^(j+1)) j) →
        ((Z n).card:ℝ) < ε*θ^n := by
  have hb' : 0 < B := by linarith
  have ht₀ : 0 < θ := by linarith
  obtain ⟨N₀,r,d,hr,hd,hw⟩ := finite_affine R k ht (show 0 < ε/2/B by positivity)
  refine ⟨r,d*B,hr,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop r,(tendsto_pow_atTop_atTop_of_one_lt hp).eventually
    (eventually_ge_atTop N₀)] with n hn hN hs
  have hw' : Schedule Z R θ d (B*θ^n) (p^n) n r := by
    refine ⟨hn,(ht' n).trans (le_mul_of_one_le_left (by positivity) hb),
      fun j hj hj' => ⟨hf _ _ (by omega),past_bound ht le_rfl (fun i _ => hz i)
        hj (hj'.trans hn)⟩,?_⟩
    intro j hj hj'
    refine (hs j hj hj').mono ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ht.le (by omega)) hb'.le) hd.le
  refine (hw hN hw' _ Subset.rfl (hf _ _ le_rfl) (hc n)).trans_lt ?_
  rw [← mul_assoc,div_mul_cancel₀ _ hb'.ne']
  exact mul_lt_mul_of_pos_right (half_lt_self he) (by positivity)

variable {A : Set ℕ}

lemma prefix_obstruction (R : ℕ) (hp : 1 < p)
    (h : ((Nat.cast (R := ℝ) ∘ sumRep A) ≪ (fun _ => (1:ℝ)))) (he : 0 < ε) :
    ∃ (r : ℕ) (δ : ℝ), 0 < r ∧ 0 < δ ∧ ∀ᶠ n in atTop,
      (∀ j, n-r ≤ j → j < n → Cover (levels A p) R (δ*√(p:ℝ)^(j+1)) j) →
        ((levels A p n).card:ℝ) < ε*√(p:ℝ)^n := by
  obtain ⟨C,k,hc,hC⟩ := actual_cap h
  refine final_level R (root_rate hp) he (fun n => cap_boxes hc hC (p^n))
    (le_add_of_nonneg_right (sqrt_nonneg _)) (levels_bound p hc) ?_ hp ?_
  · intro i j hij
    exact (box_range _ _).trans (range_mono (Nat.pow_le_pow_right (by omega) hij))
  · intro n
    rw [← root_level,Real.sqrt_sq (by positivity)]

theorem syndetic_affine (R : ℕ) (hp : 1 < p)
    (h : ((Nat.cast (R := ℝ) ∘ sumRep A) ≪ (fun _ => (1:ℝ))))
    (hd : 0 < (A+A).lowerDensity) :
    ∃ (r : ℕ) (δ : ℝ), 0 < r ∧ 0 < δ ∧ ∀ᶠ n in atTop,
      ∃ j, n-r ≤ j ∧ j < n ∧ fresh (levels A p) R (δ*√(p:ℝ)^(j+1)) j := by
  have hg := (positive_iff_growth h).mp hd
  obtain ⟨r,δ,hr,hδ,hh⟩ := prefix_obstruction R hp h (half_pos hg)
  refine ⟨r,δ,hr,hδ,?_⟩
  have hl := growth_eventual (half_lt_self hg)
  filter_upwards [hh,(tendsto_pow_atTop_atTop_of_one_lt hp).eventually hl]
    with n hn hu
  by_contra! hf
  have ht : √(↑(p^n):ℝ) = √(p:ℝ)^n := by
    rw [← root_level,Real.sqrt_sq (by positivity)]
  rw [ht] at hu
  exact (hn fun j hj hj' => by_contra (fun he => hf j hj hj' (fresh_iff.mpr he))).not_ge hu

theorem affine_zero (R : ℕ) (hp : 1 < p)
    (h : ((Nat.cast (R := ℝ) ∘ sumRep A) ≪ (fun _ => (1:ℝ))))
    (hs : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
      ∃ D : Finset RealLine, D.card ≤ R ∧
        ((misses (levels A p (j+1)) (levels A p j) D).card:ℝ) ≤ δ*√(p:ℝ)^(j+1)) :
    (A+A).upperDensity = 0 := by
  apply Tendsto.limsup_eq (small_levels_zero hp ?_)
  intro ε he
  obtain ⟨r,δ,_,hδ,hh⟩ := prefix_obstruction R hp h he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hs δ hδ)
  filter_upwards [hh,eventually_ge_atTop (N+r)] with n hn hn'
  refine hn (fun j hj _ => ?_)
  obtain ⟨D,hd,hm⟩ := hN j (by omega)
  exact real_cover D hd hm

end Erdos749.Affine
