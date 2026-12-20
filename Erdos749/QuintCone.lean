import Erdos749.QuintLevel

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Quint

/-! On both sides of the duality we use the *actual* number of
holes. Equality need only hold on globally capped inputs: any identity
from the full cap ideal can be used, with unrestricted multipliers. -/

open Exposure
variable {n N L : ℕ} {h : ℕ → ℝ} {ψ : M →ₗ[ℝ] ℝ} {f : M} {b η : ℝ}

inductive Cone (L : ℕ) : M → Prop
  | old {P} : Shield.Cone L P → Cone L P
  | square {P} : Exposure.Polynomial 5 L P → Cone L (P^2)
  | localTest {n P} (q : M) : n < L → MarkedPoly n L P →
      (∀ F, Budget 8 n L F → 0 ≤ P F + q (reps n F)) → Cone L (P + q ∘ reps n)
  | add {P Q} : Cone L P → Cone L Q → Cone L (P+Q)
  | scale {P} {c : ℝ} : 0 ≤ c → Cone L P → Cone L (c • P)

lemma Cone.sound (hf : Cone L f) {F : V} (hF : F ⊆ range L)
    (hc : ∀ n, sumRep (↑F : Set ℕ) n ≤ 8) : 0 ≤ f F := by
  induction hf with
  | old hp => exact hp.sound hc
  | square => rw [Pi.pow_apply]; exact sq_nonneg _
  | localTest _ _ _ hg => exact hg F ⟨hF,hc _⟩
  | add _ _ h₁ h₂ => exact add_nonneg h₁ h₂
  | scale hh _ ih => exact mul_nonneg hh ih

lemma Level.positive (hp : Level L h ψ) (hf : Cone L f) : 0 ≤ ψ f := by
  induction hf with
  | old hh => exact hp.toLevel.positive hh
  | square hh => exact hp.five hh
  | @localTest n P q hn hf hh =>
    obtain ⟨v,hv,_,he,hg⟩ := hp.marginal n hn
    rw [map_add,he _ hf,hg,← map_add]
    exact hv _ hh
  | add _ _ h₁ h₂ => rw [map_add]; exact add_nonneg h₁ h₂
  | scale hh _ ih => rw [map_smul,smul_eq_mul]; exact mul_nonneg hh ih

def holes (N : ℕ) := ∑ n ∈ range N, Exposure.miss n

lemma holes_read (N) (F : V) :
    holes N F = ((range N).filter (fun n => sumRep (↑F : Set ℕ) n = 0)).card := by
  rw [holes,Finset.sum_apply]
  unfold Exposure.miss
  rw [sum_boole]

def Proof (N L : ℕ) (b : ℝ) :=
  ∃ P, Cone L P ∧ ∀ F ⊆ range L, (∀ n, sumRep (↑F : Set ℕ) n ≤ 8) → holes N F = b + P F

theorem Proof.sound (hp : Proof N L b) {F : V} (hF : F ⊆ range L)
    (hc : ∀ n, sumRep (↑F : Set ℕ) n ≤ 8) :
    b ≤ ((range N).filter (fun n => sumRep (↑F : Set ℕ) n = 0)).card := by
  obtain ⟨P,hP,he⟩ := hp
  rw [← holes_read,he _ hF hc]
  exact le_add_of_nonneg_right (hP.sound hF hc)

lemma Proof.dual (hc : Proof N L b) (hN : N ≤ L) (hp : Level L h ψ) :
    b ≤ ∑ n ∈ range N, h n := by
  obtain ⟨P,hP,he⟩ := hc
  have hh : ψ (holes N) = ψ ((fun _ => b) + P) :=
    hp.support fun F hF hs => he F hF hs.2
  rw [holes,map_sum,map_add,hp.unit] at hh
  exact (le_add_of_nonneg_right (hp.positive hP)).trans (hh.symm.le.trans
    (sum_le_sum fun n hn => (hp.hole ((mem_range.mp hn).trans_le hN)).2))

theorem no_gap (hη : 0 < η) :
    ∀ᶠ N in atTop, ∀ L ≥ N, ∀ b, Proof N L b → b < η*N := by
  obtain ⟨_,_,hp,hs⟩ := feasible hη
  filter_upwards [hs] with N hn L hL b hb
  exact (hb.dual hL (hp L)).trans_lt hn

end Erdos749.Moment.Quint
