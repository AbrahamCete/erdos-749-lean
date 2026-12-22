import Erdos749.TideLoss

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise ComplexConjugate
noncomputable section
namespace Erdos749.Tide

variable {a b d i j k l m n N M P D L T K C : ℕ} {A : Set ℕ} {c u v : ℝ}
variable {B η ε : ℝ}

def Light (A : Set ℕ) (B : ℝ) :=
  ∀ᶠ N in atTop, energy A N ≤ B * N^2

def Quiet (A : Set ℕ) (η : ℝ) :=
  ∃ D : ℕ, 0 < D ∧ ∀ᶠ N in atTop, signal A D N ≤ η * N^2

def Tight (A : Set ℕ) := ∀ η : ℝ, 0 < η → Quiet A η

lemma light (h : ∀ t, sumRep A t ≤ C) : Light A (9 * (C : ℝ)^2) := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hh : (2*(n : ℝ)+1) ≤ 3*n := by
    have := (show (1 : ℝ) ≤ n by exact_mod_cast hn)
    linarith
  apply (total h n).trans
  exact le_trans (b:=(3*(n : ℝ))^2*C^2) (by gcongr) (by ring_nf; exact le_rfl)

lemma small_loss (B : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∃ j : ℕ, 0 < j ∧ loss B c (ε*c^2/8) j < ε := by
  have h (x : ℝ) : Tendsto (fun j : ℕ => x/(j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he : Tendsto (loss B c (ε*c^2/8)) atTop (𝓝 (ε/2)) := by
    have hf := (h 1).add ((((h 2).pow 2).mul_const B).const_add (4*(ε*c^2/8)) |>.div_const (c^2))
    rw [show (0 : ℝ) + (4*(ε*c^2/8) + 0^2*B)/c^2 = ε/2 by field_simp; ring] at hf
    exact hf
  exact ((eventually_gt_atTop 0).and (he.eventually_lt_const (half_lt_self hε))).exists

theorem allowance (hb : Broad A c) (he : Light A B) (hc : 0 < c)
    (hj : 0 < j) (hd : 0 < D)
    (hs : ∀ᶠ N in atTop, signal A D N ≤ η * N^2) :
    1 - loss B c η j ≤ (raise A (2*D*j) + raise A (2*D*j)).lowerDensity := by
  apply lit
  filter_upwards [he,hs,hb (8*D*j) (by positivity),
    eventually_ge_atTop ((2*D*j)*(8*D*j))] with N hE hS hB hn
  exact raid hc hj hd hn hB hS hE

theorem amplify (hb : Broad A c) (he : Light A B) (hc : 0 < c)
    (hε : 0 < ε) (hs : Quiet A (ε*c^2/8)) :
    ∃ L : ℕ, 0 < L ∧ 1 - ε < (raise A L + raise A L).lowerDensity := by
  obtain ⟨j,hj,hv⟩ := small_loss B hc hε
  obtain ⟨D,hd,hD⟩ := hs
  exact ⟨2*D*j,by positivity,lt_of_lt_of_le (by linarith) (allowance hb he hc hj hd hD)⟩

theorem peak (hl : 0 < L) (A : Set ℕ) (N : ℕ) :
    Grove.peak (raise A L) N ≤ 16*L * Grove.peak A N := by
  apply Grove.peak_le.mpr
  intro t ht
  apply (transfer A (offsets L) t).trans
  refine (sum_le_sum (g:=fun _ => Grove.peak A N) fun p _ =>
    Grove.peak_le.mp le_rfl _ (show t - (p.1+p.2) < N by omega)).trans ?_
  rw [sum_const, smul_eq_mul, card_product, ← sq]
  exact Nat.mul_le_mul_right _ (offsets_sq hl)

end Erdos749.Tide
