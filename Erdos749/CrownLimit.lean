import Erdos749.CrownSupply

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Crown

open Mosaic Quint Localize Sextet Zenith
variable {s d H L N J : ℕ} {h : ℕ → ℝ} {ψ : M →ₗ[ℝ] ℝ} {f : M} {b η : ℝ}

/-- Cap eight, exact patch marginals, and full degree-six squares
simultaneously on every horizon, for one projective family. -/
theorem growing (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ B : ℝ, 1 < B ∧ ∀ s d : ℕ,
      ∃ (h : ℕ → ℝ) (ω : ℕ → M →ₗ[ℝ] ℝ), Projective ω ∧
        (∀ L, Mosaic.Level s d L h (ω L)) ∧
        (∀ H : ℕ, ∀ P : M, Exposure.Polynomial 6 H P → 0 ≤ ω H (P^2)) ∧
        ∀ J : ℕ, C*B^s*(d+17*s+23:ℝ)^2 ≤ J → ∑ n ∈ range J, h n < η*J := by
  obtain ⟨C,hC,B,hB,h⟩ := supply hη
  have hb : 0 < B := by linarith
  refine ⟨C*B,by positivity,B,hB,fun s d => ?_⟩
  obtain ⟨δ,σ,τ,ρ,a,ha,hp,he⟩ := h (s+1) (d+17*s+22) (by omega) (by omega)
  refine ⟨Shield.slack a δ,fun L => law a (d+17*s+22) τ (range L),?_,
    fun L => ?_,fun H _ hP => square_six (hp H) hP,fun J hJ => he J ?_⟩
  · exact fun _ _ h _ => projective a (range_mono h) _
  · have hl := ha.level (d := d) (by omega) (by omega) (hp L)
    exact ⟨hl.toLevel,hl.quint,hl.support,hl.actual,
      fun T ht hs B hb hg => hl.patch T ht (by omega) B hb hg⟩
  push_cast
  exact le_trans (le_of_eq (by ring)) hJ

theorem feasible (s d : ℕ) (hη : 0 < η) :
    ∃ (h : ℕ → ℝ) (ω : ℕ → M →ₗ[ℝ] ℝ), Projective ω ∧
      (∀ L, Mosaic.Level s d L h (ω L)) ∧
      (∀ H : ℕ, ∀ P : M, Exposure.Polynomial 6 H P → 0 ≤ ω H (P^2)) ∧
      ∀ᶠ N in atTop, ∑ n ∈ range N, h n < η*N := by
  obtain ⟨C,_,B,_,g⟩ := growing hη
  obtain ⟨h,ω,hw,hp,hs,hc⟩ := g s d
  exact ⟨h,ω,hw,hp,hs,(tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop _)).mono hc⟩

lemma resize {P : M} (h : Exposure.Polynomial d H P) (hh : L ≤ H) :
    Exposure.Polynomial d L P := by
  obtain ⟨w,hw⟩ := h
  refine ⟨w,fun F hF => ?_⟩
  rw [hw F (hF.trans (range_mono hh))]
  symm
  apply sum_subset (filter_subset_filter _ (powerset_mono.mpr (range_mono hh)))
  intro X hx hn
  have he : ¬ X ⊆ F := fun hu => hn
    (mem_filter.mpr ⟨mem_powerset.mpr (hu.trans hF),(mem_filter.mp hx).2⟩)
  simp [Exposure.query,he]

lemma all_scales {ω : ℕ → M →ₗ[ℝ] ℝ} (hw : Projective ω)
    (hp : Mosaic.Level s d L h (ω L))
    (hs : ∀ H : ℕ, ∀ P : M, Exposure.Polynomial 6 H P → 0 ≤ ω H (P^2)) (H : ℕ) :
    ∀ P : M, Exposure.Polynomial 6 H P → 0 ≤ ω L (fun F => (P (range H ∩ F))^2) := by
  intro P hP
  rcases le_total H L with hh|hh
  · change 0 ≤ ω L (fun F => (P^2) (range H ∩ F))
    rw [hw H L hh]
    exact hs H P hP
  have he : ω L (fun F => (P (range H ∩ F))^2) = ω L (P^2) :=
    hp.respects fun F hF => by rw [inter_eq_right.mpr (hF.trans (range_mono hh)),Pi.pow_apply]
  rw [he]
  exact hs L P (resize hP hh)

/-- No relation between the tested prefix J and the square horizon H
is required. The ambient length L need only contain the tested prefix. -/
theorem growing_no_gap (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ B : ℝ, 1 < B ∧ ∀ s d J H L : ℕ,
      C*B^s*(d+17*s+23:ℝ)^2 ≤ J → J ≤ L → ∀ b, Sextet.Proof s d J H L b → b < η*J := by
  obtain ⟨C,hC,B,hB,h⟩ := growing hη
  refine ⟨C,hC,B,hB,fun s d J H L hJ hj b hb => ?_⟩
  obtain ⟨h,ω,hw,hp,hs,he⟩ := h s d
  exact (hb.dual hj (hp L) (all_scales hw (hp L) hs H)).trans_lt (he J hJ)

end Erdos749.Moment.Crown
