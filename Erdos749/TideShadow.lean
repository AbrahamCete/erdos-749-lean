import Erdos749.TideBudget

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise ComplexConjugate
noncomputable section
namespace Erdos749.Tide

variable {a b d i j k l m n N M P D L T K C : ℕ} {A : Set ℕ} {c u v : ℝ}
variable {B ε : ℝ}

theorem proxy (hc : 0 < c) (hb : Broad A c) (he : Light A B)
    (hε : 0 < ε) (hs : Quiet A (ε*c^2/8)) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ N in atTop, ∀ Y : Set ℕ,
      ((dark (raise Y L) N).card : ℝ) ≤ ε * N + 2 * breach A Y N / c := by
  obtain ⟨j,hj,hv⟩ := small_loss B hc hε
  obtain ⟨D,hd,hD⟩ := hs
  refine ⟨2*D*j,by positivity,?_⟩
  filter_upwards [he,hD,hb (8*D*j) (by positivity),
    eventually_ge_atTop ((2*D*j)*(8*D*j))] with N hE hS hB hn Y
  exact (mismatch Y hc hj hd hn hB hS hE).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right hv.le (by positivity)) _)

def licence (c : ℝ) (k : ℕ) := 1/(2*(k : ℝ)) * c^2/8

theorem shadow (hc : 0 < c) (hb : Broad A c) (he : Light A B)
    (hk : 0 < k) (hs : Quiet A (licence c k)) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ N in atTop, ∀ Y : Set ℕ,
      4*(k : ℝ)*breach A Y N ≤ c*N →
      k*(box (raise Y L + raise Y L)ᶜ N).card ≤ N := by
  obtain ⟨L,hL,h⟩ := proxy hc hb he (by positivity : 0 < 1/(2*(k : ℝ))) hs
  refine ⟨L,hL,?_⟩
  filter_upwards [h] with N hh Y hy
  have hx : 2*(breach A Y N : ℝ)/c ≤ 1/(2*(k : ℝ))*N := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hc (by positivity)]
    nlinarith only [hy]
  have hw : (k : ℝ)*((dark (raise Y L) N).card : ℝ) ≤ N := by
    refine le_trans (mul_le_mul_of_nonneg_left ((hh Y).trans (add_le_add_right hx _))
      (by positivity : (0 : ℝ) ≤ k)) (le_of_eq ?_)
    field_simp
    ring
  have hE : dark (raise Y L) N = box (raise Y L + raise Y L)ᶜ N := by
    ext x; simp [dark, mem_box]
  rw [hE] at hw
  exact_mod_cast hw

open Grove in
theorem eviction (hc : 0 < c) (hb : Broad A c) (he : Light A B)
    (hk : 2 ≤ k) (hr : Rate (pace k)) (hs : Quiet A (licence c k)) (D : ℕ) :
    ∀ᶠ N in atTop, ∀ Y : Set ℕ, Grove.peak Y N ≤ D*(pace k N+1) →
      ∃ M, Grove.late k N ≤ M ∧ 2*M ≤ N ∧ c*M < 4*(k : ℝ)*breach A Y M := by
  obtain ⟨L,hL,h⟩ := shadow hc hb he (by omega : 0 < k) hs
  obtain ⟨T,ht⟩ := eventually_atTop.mp h
  filter_upwards [late_large hr (16*L*D),
    (late_grows hr).eventually (eventually_ge_atTop T)] with N hu hl Y hy
  by_contra! h'
  apply hu.not_ge
  refine cost_below (A:=raise Y L) ?_ ?_
  · intro t hT
    have hh := Grove.peak_le.mp (Tide.peak hL Y N) t (by omega)
    rw [mul_assoc (16*L) D]
    exact hh.trans (Nat.mul_le_mul_left _ hy)
  · intro M hm hM
    exact ht M (le_trans hl hm) Y (h' M hm (by omega))

end Erdos749.Tide
