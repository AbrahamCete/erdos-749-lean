import Erdos749.EstuaryBudget

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Estuary
open Trellis Harbor Splice Narrows
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

lemma ceiling (S : Set ℕ) : S.lowerDensity ≤ 1 := by
  refine liminf_le_of_le (isBoundedUnder_of_eventually_ge (a:=0) ?_) ?_
  · filter_upwards with n
    rw [partial_eq,preCount];positivity
  intro b hb
  obtain ⟨N,hN,hp⟩ := (hb.and (eventually_gt_atTop 0)).exists
  apply hN.trans
  rw [partial_eq,div_le_iff₀ (by positivity : 0 < (N:ℝ)),one_mul,preCount]
  exact_mod_cast (card_le_card (box_range S N)).trans_eq (card_range N)

/-- Coupled response to arbitrary budgets, not just monotone ones.
The order between budgets is preserved on the nose and the size
inequality is valid at every cutoff, including initial zero budgets. -/
theorem coupling :
    ∃ (S : Set ℕ) (U : Collection) (D : ℝ) (H : ℕ),
      0 < D ∧ 0 < H ∧ (∀ t : ℕ, t ∈ S+S) ∧
      (∀ᶠ N : ℕ in atTop, ∀ t ≤ N, (sumRep S t:ℝ) ≤ D*squared (log N)) ∧
      Monotone U ∧ (∀ G, U G ⊆ S) ∧
      (∀ (G : ℕ → ℕ) (x : ℕ), preCount (U G) x ≤ G x*√(x:ℝ)) ∧
      (∀ (G : ℕ → ℕ) (k : ℕ), 1 ≤ k → (∀ᶠ x in atTop, H*k ≤ G x) →
        1-2*exp (-(k:ℝ)^2) ≤ (U G + U G).lowerDensity) ∧
      ∀ G, Tendsto G atTop atTop → (U G + U G).lowerDensity = 1 := by
  obtain ⟨S,T,D,H,h⟩ := universal
  exact ⟨S,T ∘ throttle H,D,H,h.positive,h.cost,h.complete,h.bound,
    h.nested.comp (throttle_mono H),fun _ => h.inside _,h.funded,
    fun _ _ hk hg => h.loss hk (throttle_above hg),
    fun _ hg => le_antisymm (ceiling _) (h.limit hg)⟩

theorem full {G : ℕ → ℕ} (hg : Tendsto G atTop atTop) :
    ∃ U : Set ℕ, (U+U).lowerDensity = 1 ∧ Pace U squared ∧
      ∀ x : ℕ, preCount U x ≤ G x*√(x:ℝ) := by
  obtain ⟨S,T,D,H,h⟩ := universal
  exact ⟨T (throttle H G),le_antisymm (ceiling _) (h.limit hg),h.pace _,h.funded G⟩

end Erdos749.Estuary
