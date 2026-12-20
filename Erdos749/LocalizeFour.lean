import Erdos749.LocalizeSlack

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Localize

/-! The degree-eight moment relaxation on Boolean variables with
deterministic coverage slacks. It includes the full localizing matrices
for every cap and coverage constraint, not just their scalar means. -/

variable {a : Coin} {h : ℕ → ℝ} {K L N : ℕ} {δ : ℝ} {ψ : M →ₗ[ℝ] ℝ}

structure LevelFour (L : ℕ) (h : ℕ → ℝ) (ψ : M →ₗ[ℝ] ℝ) : Prop where
  respects : ∀ {f g : M}, (∀ F ⊆ range L, f F = g F) → ψ f = ψ g
  unit : ∀ x : ℝ, ψ (fun _ => x) = x
  slack : ∀ n, 0 ≤ h n ∧ h n ≤ 1
  square : ∀ {P}, Exposure.Polynomial 4 L P → 0 ≤ ψ (P^2)
  lower : ∀ {P}, Exposure.Polynomial 3 L P → ∀ n, 0 ≤ ψ (P^2 * strict n)
  upper : ∀ {P}, Exposure.Polynomial 3 L P → ∀ n, ψ (P^2 * strict n) ≤ 4*ψ (P^2)
  cover : ∀ {P}, Exposure.Polynomial 3 L P → ∀ n < L,
    (1-h n)*ψ (P^2) ≤ ψ (P^2 * strict n)

lemma Fits.level (ha : Fits a δ) (hr : Ready a (slackAt K δ))
    (ht : ∀ n ≥ 2*K, 2-128*δ ≤ a.total n) (L) :
    LevelFour L (slackAt K δ) (Octa.E a (range L)) := by
  refine ⟨Octa.cong a,Octa.constant a _,fun n => ?_,fun hp => (hr.1 L).square hp,
    fun hp n => (localized ha hp n).1,fun hp n => (localized ha hp n).2.1,?_⟩
  · have := ha.small
    have := ha.pos
    unfold slackAt
    split <;> constructor <;> linarith
  · intro P hp n hn
    unfold slackAt
    split_ifs with hh
    · simpa only [sub_self,zero_mul] using (localized ha hp n).1
    · exact (localized ha hp n).2.2 hn (ht _ (by omega))

theorem witness (hN : 512^5 ≤ N) :
    ∃ (a : Coin) (h : ℕ → ℝ), Ready a h ∧
      (∀ L, LevelFour L h (Octa.E a (range L))) ∧
      ∑ n ∈ range N, h n ≤ 199*(N:ℝ)^(4/5:ℝ) := by
  obtain ⟨δ,K,hδ,hd,hk,hs⟩ := parameters hN
  obtain ⟨a,ha,hr,ht⟩ := fitted hδ hd hk
  exact ⟨a,slackAt K δ,hr,ha.level hr ht,hs⟩

/-- Feasibility at every horizon, including all sums beyond the
horizon in the cap constraints. The functional need not be positive
on functions other than the specified tests. -/
theorem feasible (hN : 512^5 ≤ N) (L : ℕ) :
    ∃ (h : ℕ → ℝ) (ψ : M →ₗ[ℝ] ℝ), LevelFour L h ψ ∧
      ∑ n ∈ range N, h n ≤ 199*(N:ℝ)^(4/5:ℝ) := by
  obtain ⟨a,h,_,hf,hs⟩ := witness hN
  exact ⟨h,_,hf L,hs⟩

end Erdos749.Moment.Localize
