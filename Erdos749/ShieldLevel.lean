import Erdos749.ShieldLaw
import Erdos749.ShieldLinear
import Erdos749.LocalizeFour

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa Erdos749.Moment.Prism
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Shield

/-! A projective family at ordered cap eight with arbitrarily
small upper mean slack. The upper localizer uses X+D, not X+D/2:
it is as strong as integer rounding permits. -/

open Localize Exposure
variable {a : Coin} {δ η : ℝ} {n L : ℕ}

def hits8 (n : ℕ) := strict n + D n

lemma cap (n) (F : V) : hits8 n F ≤ 4 ↔ sumRep (↑F : Set ℕ) n ≤ 8 := by
  rw [hits8,Pi.add_apply,strict,D,ordered,← Nat.cast_add,Nat.cast_le_ofNat]
  unfold Moment.diag
  split_ifs <;> omega

structure Level (L : ℕ) (h : ℕ → ℝ) (ψ : M →ₗ[ℝ] ℝ) : Prop
    extends LevelFour L h ψ where
  even : ∀ {P}, Exposure.Polynomial 3 L P → ∀ n, ψ (P^2 * hits8 n) ≤ 4*ψ (P^2)
  diagonal : ∀ {P}, Exposure.Polynomial 3 L P → ∀ n, 0 ≤ ψ (P^2 * D n) ∧ ψ (P^2 * D n) ≤ ψ (P^2)
  local_law : ∀ n < L, ∃ v, Draw.On v (Budget 8 n L) ∧ v.E (Exposure.miss n) ≤ h n ∧
    ∀ f, MarkedPoly n L f → ψ f = v.E f

lemma Profile.even {P : M} (h : Profile a δ) (hp : Exposure.Polynomial 3 L P) (n) :
    Octa.E a (range L) (P^2 * hits8 n) ≤ 4*Octa.E a (range L) (P^2) := by
  rw [hits8,mul_add,map_add]
  obtain ⟨_,hd,hz⟩ := diagonal a hp n
  by_cases hh : midProb a n = 0
  · rw [hz hh,add_zero]
    exact (localized h.toFits hp n).2.1
  unfold midProb at hh
  split_ifs at hh with hn
  · have ht := h.mid _ hh
    rw [show 2*(n/2)=n by omega] at ht
    have hu := (localized_reserve h.toFits hp n (by norm_num : (0:ℝ) ≤ 1)
      (by linarith [h.small])).2.1
    linarith only [hu,hd]
  exact (hh rfl).elim

lemma Profile.level (h : Profile a δ) (L) :
    Level L (Shield.slack a δ) (Octa.E a (range L)) := by
  refine ⟨⟨Octa.cong a,Octa.constant a _,h.bounds,fun hp => (h.gram L).square hp,
    fun hp n => (localized h.toFits hp n).1,fun hp n => (localized h.toFits hp n).2.1,
    ?_⟩,fun hp => h.even hp,fun hp n => ⟨(diagonal a hp n).1,(diagonal a hp n).2.1⟩,
    fun _ hn => marked h hn⟩
  intro P hp n hn
  unfold Shield.slack
  split_ifs with hh
  · exact (localized h.toFits hp n).2.2 hn hh
  · simpa only [sub_self,zero_mul] using (localized h.toFits hp n).1

theorem feasible (hη : 0 < η) :
    ∃ (a : Coin) (h : ℕ → ℝ), (∀ L, Level L h (Octa.E a (range L))) ∧
      ∀ᶠ N in atTop, ∑ n ∈ range N, h n < η*N := by
  obtain ⟨δ,a,h,hc⟩ := for_budget hη
  exact ⟨a,_,h.level,hc⟩

end Erdos749.Moment.Shield
