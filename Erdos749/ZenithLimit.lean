import Erdos749.ZenithSupply

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Zenith

open Mosaic Quint Localize Sextet
variable {s d H L N J : ℕ} {h : ℕ → ℝ} {ψ : M →ₗ[ℝ] ℝ} {f : M} {b η : ℝ}

/-- A sharp exponential window, up to constants in the exponent, for one
projective family at cap eight with simultaneous control of late prefixes. -/
theorem growing (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ B : ℝ, 1 < B ∧ ∀ s d N : ℕ, C*B^s*(d+17*s+23:ℝ)^2 ≤ N →
      ∃ (h : ℕ → ℝ) (ω : ℕ → M →ₗ[ℝ] ℝ), Projective ω ∧
        (∀ L, Mosaic.Level s d L h (ω L)) ∧
        (∀ H : ℕ, C*span H ≤ N → ∀ P : M, Exposure.Polynomial 6 H P → 0 ≤ ω H (P^2)) ∧
        (∀ H : ℕ, C*N < span H → ∃ P : M, Exposure.Polynomial 6 H P ∧ ω H (P^2) < 0) ∧
        ∀ J : ℕ, N ≤ J → ∑ n ∈ range J, h n < η*J := by
  obtain ⟨C,hC,B,hB,h⟩ := supply hη
  have hb : 0 < B := by linarith
  refine ⟨C*B,by positivity,B,hB,fun s d N hN => ?_⟩
  have hn : C*B^(s+1)*((d+17*s+22:ℕ)+1:ℝ)^2 ≤ N := by
    push_cast
    apply le_trans _ hN
    exact le_of_eq (by ring)
  obtain ⟨δ,σ,a,ha,hp,hg,he⟩ := h (s+1) (d+17*s+22) N (by omega) (by omega) hn
  refine ⟨Shield.slack a δ,fun L => Mosaic.E a (d+17*s+22) (range L),?_,
    (stock_mono ha (Nat.le_succ s)).level (by omega) (by omega),fun H hH => hp H ?_,fun H hH => hg H ?_,he⟩
  · exact fun _ _ h _ => projective a (range_mono h) _
  · exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le hB.le)
      (zero_le_one.trans (span_ge H))).trans hH
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le hB.le)
    (Nat.cast_nonneg N)) hH

/-- Even squares using exponentially more bits than the prefix whose
holes are being counted cannot certify a positive gap in this cone. -/
theorem growing_no_gap (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ B : ℝ, 1 < B ∧ ∀ s d J H L : ℕ,
      C*B^s*(d+17*s+23:ℝ)^2 ≤ J → C*span H ≤ J →
      J ≤ L → H ≤ L → ∀ b, Sextet.Proof s d J H L b → b < η*J := by
  obtain ⟨C,hC,B,hB,h⟩ := growing hη
  refine ⟨C,hC,B,hB,fun s d J H L hJ hH hj hh b hb => ?_⟩
  obtain ⟨h,ω,hw,hp,hs,_,he⟩ := h s d J hJ
  apply lt_of_le_of_lt (hb.dual hj (hp L) ?_) (he J le_rfl)
  intro P hP
  change 0 ≤ ω L (fun F => (P^2) (range H ∩ F))
  rw [hw H L hh]
  exact hs H hH P hP

end Erdos749.Moment.Zenith
