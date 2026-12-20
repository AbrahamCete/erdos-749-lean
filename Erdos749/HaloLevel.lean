import Erdos749.HaloPattern

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Halo

open Mosaic Quint Localize Sextet Zenith
variable {s d H L N J n : ℕ} {h : ℕ → ℝ} {ψ : M →ₗ[ℝ] ℝ} {f : M} {b η : ℝ}

/-- Upper-cap moment relaxation of order six, with local laws on
joint representation patterns and the actual hole indicators. -/
structure Level (s d L : ℕ) (h : ℕ → ℝ) (ψ : M →ₗ[ℝ] ℝ) : Prop
    extends toMosaic : Mosaic.Level s d L h ψ where
  sixth : ∀ {P : M}, Exposure.Polynomial 6 L P → 0 ≤ ψ (P^2)
  fifth : ∀ {P : M}, Exposure.Polynomial 5 L P → ∀ n G, G ⊆ tray n → 0 ≤ ψ (P^2 * Halo.upper G)

lemma Level.rounded (hp : Level s d L h ψ) (hf : Exposure.Polynomial 5 L f) (n) :
    ψ (f^2 * Shield.hits8 n) ≤ 4 * ψ (f^2) := by
  have hh := hp.fifth hf n _ (subset_refl _)
  have he : f^2 * upper (tray n) = (4:ℝ) • (f^2) - f^2 * Shield.hits8 n := by
    funext F
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,upper,score_tray]
    ring
  rwa [he,map_sub,map_smul,smul_eq_mul,sub_nonneg] at hh

theorem Level.ordered_cap (hp : Level s d L h ψ) (hf : Exposure.Polynomial 5 L f) (n) :
    ψ (fun F => f F ^ 2 * (sumRep (↑F : Set ℕ) n:ℝ)) ≤ 8 * ψ (f^2) := by
  have hs : pairsAt n ⊆ tray n := by
    unfold tray;split
    · exact subset_insert _ _
    exact subset_refl _
  have hh := add_nonneg (hp.fifth hf n _ (subset_refl _)) (hp.fifth hf n _ hs)
  have he : f^2 * upper (tray n) + f^2 * upper (pairsAt n) =
      (8:ℝ) • (f^2) - (fun F => f F ^ 2 * (sumRep (↑F : Set ℕ) n:ℝ)) := by
    funext F
    simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,upper,score_tray,
      score_strict,Shield.hits8,strict,Shield.D,ordered,Pi.pow_apply]
    push_cast
    ring
  rwa [← map_add,he,map_sub,map_smul,smul_eq_mul,sub_nonneg] at hh

theorem growing (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ B : ℝ, 1 < B ∧ ∀ s d : ℕ,
      ∃ (h : ℕ → ℝ) (ω : ℕ → M →ₗ[ℝ] ℝ), Projective ω ∧
        (∀ L, Level s d L h (ω L)) ∧
        ∀ J : ℕ, C*B^s*(d+17*s+41:ℝ)^2 ≤ J → ∑ n ∈ range J, h n < η*J := by
  obtain ⟨C,hC,B,hB,h⟩ := Crown.supply_for hη (fun x => x^4) (fun _ hx => by positivity)
  have hb : 0 < B := by linarith
  refine ⟨C*B^2,by positivity,B,hB,fun s d => ?_⟩
  let R := d+17*s+40
  have hR : 40 ≤ R := by unfold R;omega
  obtain ⟨δ,σ,τ,ρ,a,ha,hm,hp,he⟩ := h (s+2) R (by omega) (by omega)
  have hu : Uniform a R δ σ ρ τ := ⟨hp,stock_mono ha.toStock (by omega),hR,hm⟩
  refine ⟨Shield.slack a δ,fun L => Crown.law a R τ (range L),?_,
    fun L => ?_,fun J hJ => he J ?_⟩
  · exact fun _ _ h _ => Crown.projective a (range_mono h) _
  · have hl := ha.level (d := d) (by omega) (by unfold R;omega) (hp L)
    exact ⟨⟨hl.toLevel,hl.quint,hl.support,hl.actual,
      fun T ht hs B hb hg => hl.patch T ht (by omega) B hb hg⟩,fun {_} hf => Crown.square_six (hp L) hf,
      fun {_} hf _ _ hs => hu.any hf hs⟩
  unfold R
  push_cast
  exact le_trans (le_of_eq (by ring)) hJ

theorem feasible (s d : ℕ) (hη : 0 < η) :
    ∃ (h : ℕ → ℝ) (ω : ℕ → M →ₗ[ℝ] ℝ), Projective ω ∧
      (∀ L, Level s d L h (ω L)) ∧
      ∀ᶠ N in atTop, ∑ n ∈ range N, h n < η*N := by
  obtain ⟨C,_,B,_,g⟩ := growing hη
  obtain ⟨h,ω,hw,hp,hc⟩ := g s d
  exact ⟨h,ω,hw,hp,(tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop _)).mono hc⟩

end Erdos749.Moment.Halo
