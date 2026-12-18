import Erdos749.PrimeBudget

open Finset Real Filter Module Erdos749.Packets Erdos749.Projection AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Affine

variable {p a b k u r D R H N : ℕ} {S T : Finset ℕ} {θ ε ρ : ℝ}

/-!
Small rational slopes in a low-dimensional valuation space. Neither
the height of the generators nor the number of primes in them enters.
-/

lemma fraction_code {x : ℚ} (S : Finset ℕ) (D : ℕ) (h : small (2^u) x) :
    ∃ f ∈ codes S D u, ∃ g ∈ codes S D u,
      ∀ p : S, profile x p = (↑(f p : ℕ):ℚ) - ↑(g p : ℕ) := by
  obtain ⟨a,b,ha,hb,hu,hv,he⟩ := h
  obtain ⟨f,hf,hf'⟩ := code_exists S D ha hu
  obtain ⟨g,hg,hg'⟩ := code_exists S D hb hv
  refine ⟨f,hf,g,hg,?_⟩
  intro p
  rw [profile_of_fraction ha hb he,hf',hg']
  rfl

lemma abs_of_profile {x y : ℚ} (hx : small H x) (hy : small H y)
    (he : profile x = profile y) : |x| = |y| := by
  obtain ⟨a,b,ha,hb,_,_,hx⟩ := hx
  obtain ⟨c,d,hc,hd,_,_,hy⟩ := hy
  rw [profile_of_fraction ha hb hx,profile_of_fraction hc hd hy] at he
  rw [hx,hy]
  exact (ratio_iff ha hb hc hd).mpr he

lemma small_slope_codes {U : Finset ℚ} {V : Finset Profile}
    (hu : ∀ x ∈ U, small (2^u) x) (hv : ∀ x ∈ U, profile x ∈ hull V) (D : ℕ) :
    ∃ S : Finset ℕ, S.card ≤ V.card ∧ U.card ≤ 2*(codes S D u).card^2 := by
  obtain ⟨S,hs,hsep⟩ := separates V
  have he (x) (hx : x ∈ U) := fraction_code S D (hu x hx)
  choose! f hf g hg hh using he
  refine ⟨S,hs,?_⟩
  let W := (univ : Finset Bool) ×ˢ (codes S D u ×ˢ codes S D u)
  have hc : W.card = 2*(codes S D u).card^2 := by simp [W,sq]
  rw [← hc]
  refine card_le_card_of_injOn (fun x : ℚ => (decide (0 ≤ x), f x, g x)) ?_ ?_
  · intro x hx
    exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨hf x hx,hg x hx⟩⟩
  intro x hx y hy he
  simp only [Prod.mk.injEq,decide_eq_decide] at he
  have hm := hsep _ (hv x hx) _ (hv y hy) (fun p hp => by
    rw [hh x hx ⟨p,hp⟩,hh y hy ⟨p,hp⟩,he.2.1,he.2.2])
  rcases abs_eq_abs.mp (abs_of_profile (hu x hx) (hu y hy) hm) with h|h
  · exact h
  · by_cases hx' : 0 ≤ x
    · linarith [he.1.mp hx']
    · linarith [mt he.1.mpr hx']

lemma small_slope_count {U : Finset ℚ} {V : Finset Profile}
    (hu : ∀ x ∈ U, x = 0 ∨ small (2^(u*r)) x) (hv : ∀ x ∈ U, profile x ∈ hull V)
    (hb : V.card ≤ R*r) (h : 0 < ρ) (hr : ρ < 1) (hd : 0 < D) :
    (U.card:ℝ) ≤ 1 + 2*((price ρ 1)^(2^D))^2 * ((price ρ D ^ R / ρ^u)^2)^r := by
  obtain ⟨S,hs,hc⟩ := small_slope_codes (U := U.erase 0)
    (fun x hx => (hu x (mem_of_mem_erase hx)).resolve_left (mem_erase.mp hx).1)
    (fun x hx => hv x (mem_of_mem_erase hx)) D
  have ht := code_rate h hr hd (hs.trans hb) u
  have hu' : U.card ≤ 1+2*(codes S D (u*r)).card^2 := by
    by_cases hz : 0 ∈ U
    · have h₀ := card_erase_add_one hz
      omega
    · rw [erase_eq_of_notMem hz] at hc
      omega
  have hs' : (U.card:ℝ) ≤ 1+2*((codes S D (u*r)).card:ℝ)^2 := by exact_mod_cast hu'
  refine hs'.trans (add_le_add_right ?_ _)
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2)
    (by norm_num : (0:ℝ) ≤ 2)
  rw [mul_pow,← pow_mul (price ρ D ^ R / ρ^u),mul_comm r,pow_mul,← mul_assoc] at hh
  exact hh

end Erdos749.Affine
