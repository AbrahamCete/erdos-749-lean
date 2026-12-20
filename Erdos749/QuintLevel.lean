import Erdos749.QuintPattern

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Quint

/-! A common cap-eight signed functional, exact on the cap ideal
and the hole variables, with a positive degree-ten moment matrix.
The cap and coverage localizers here still have cubic multipliers. -/

open Exposure Localize

variable {a : Coin} {δ ε η : ℝ} {n L : ℕ} {S : V} {h : ℕ → ℝ} {ψ : M →ₗ[ℝ] ℝ}

structure Level (L : ℕ) (h : ℕ → ℝ) (ψ : M →ₗ[ℝ] ℝ) : Prop
    extends Shield.Level L h ψ where
  five : ∀ {P}, Exposure.Polynomial 5 L P → 0 ≤ ψ (P^2)
  support : ∀ {f g : M}, (∀ F ⊆ range L, Safe F → f F = g F) → ψ f = ψ g
  marginal : ∀ n < L, ∃ v, Draw.On v (Budget 8 n L) ∧ v.E (Exposure.miss n) ≤ h n ∧
    (∀ f, MarkedPoly n L f → ψ f = v.E f) ∧
    (∀ q : M, ψ (q ∘ reps n) = v.E (q ∘ reps n))

lemma Like.shield (hw : Like a L ψ) (ha : Control a δ ε) :
    Shield.Level L (Shield.slack a δ) ψ := by
  have g := ha.toProfile.level L
  refine ⟨⟨hw.respects,?_,g.slack,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro x
    have hh : (fun _ : V => x) = x • Marked.test ∅ := by ext; simp [Marked.test]
    rw [hh,map_smul,hw.small (by simp),← map_smul,← hh,g.unit]
  · intro P hp
    rw [hw.inherit_plain hp le_rfl]
    exact g.square hp
  · intro P hp n
    rw [hw.inherit_strict hp]
    exact g.lower hp n
  · intro P hp n
    rw [hw.inherit_strict hp,hw.inherit_plain hp (by decide)]
    exact g.upper hp n
  · intro P hp n hn
    rw [hw.inherit_strict hp,hw.inherit_plain hp (by decide)]
    exact g.cover hp n hn
  · intro P hp n
    rw [Shield.hits8,mul_add,map_add,hw.inherit_strict hp,hw.inherit_diag hp,
      hw.inherit_plain hp (by decide),← map_add,← mul_add]
    exact g.even hp n
  · intro P hp n
    rw [hw.inherit_diag hp,hw.inherit_plain hp (by decide)]
    exact g.diagonal hp n
  intro n hn
  obtain ⟨v,hv,he,hf⟩ := g.local_law n hn
  exact ⟨v,hv,he,fun f hg => (hw.inherit_marked hg).trans (hf f hg)⟩

lemma Control.shield (ha : Control a δ ε) (L) :
    Shield.Level L (Shield.slack a δ) (psi a (range L)) := (like a L).shield ha

lemma Control.level (ha : Control a δ ε) (L) :
    Level L (Shield.slack a δ) (psi a (range L)) := by
  refine ⟨ha.shield L,fun hp => square_five ha hp,restrict a,fun n hn => ?_⟩
  obtain ⟨v,hv,he,hf⟩ := (ha.shield L).local_law n hn
  exact ⟨v,hv,he,hf,characteristic a hn hv hf⟩

lemma Level.hole (hp : Level L h ψ) (hn : n < L) :
    0 ≤ ψ (Exposure.miss n) ∧ ψ (Exposure.miss n) ≤ h n := by
  obtain ⟨v,_,he,_,hg⟩ := hp.marginal n hn
  have hh : Exposure.miss n = (fun X => if X.card = 0 then (1:ℝ) else 0) ∘ reps n := by
    ext F
    simp only [Function.comp_apply,reps_card,Exposure.miss]
  rw [hh,hg,← hh]
  exact ⟨v.pos _ (fun F => by unfold Exposure.miss; split <;> norm_num),he⟩

theorem for_budget (hη : 0 < η) :
    ∃ (δ ε : ℝ) (a : Coin), Control a δ ε ∧
      ∀ᶠ N in atTop, ∑ n ∈ range N, Shield.slack a δ n < η*N := by
  let δ := min (1/512) (η/200)
  let ε := δ^2/10000000000000000
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨a,h⟩ := supply hd (min_le_left _ _) (by unfold ε; positivity : 0 < ε)
    (by unfold ε;linarith)
  refine ⟨δ,ε,a,h,?_⟩
  filter_upwards [h.cost,eventually_gt_atTop 0] with N hn hN
  exact hn.trans_lt (mul_lt_mul_of_pos_right (by
    linarith only [hη,show δ ≤ η/200 from min_le_right _ _]) (by positivity))

theorem feasible (hη : 0 < η) :
    ∃ (a : Coin) (h : ℕ → ℝ), (∀ L, Level L h (psi a (range L))) ∧
      ∀ᶠ N in atTop, ∑ n ∈ range N, h n < η*N := by
  obtain ⟨δ,_,a,h,hc⟩ := for_budget hη
  exact ⟨a,_,h.level,hc⟩

end Erdos749.Moment.Quint
