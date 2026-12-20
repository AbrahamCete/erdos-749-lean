import Erdos749.ClaspLevel

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Clasp

open Mosaic Quint Localize Sextet Zenith Halo
variable {s d H L N J n : ℕ} {h : ℕ → ℝ} {ψ : M →ₗ[ℝ] ℝ} {f : M} {b η : ℝ}

/-- A square may now carry an arbitrary nonnegative two-coordinate table. -/
inductive Cone (s d L : ℕ) : M → Prop
  | old {P} : Halo.Cone s d L P → Cone s d L P
  | localize {P} {e : V} (c : M) : Exposure.Polynomial 5 L P → e.card ≤ 2 →
      (∀ X ⊆ e, 0 ≤ c X) → Cone s d L (P^2 * fun F : V => c (F ∩ e))
  | add {P Q} : Cone s d L P → Cone s d L Q → Cone s d L (P+Q)

lemma Cone.sound (hf : Cone s d L f) {F : V} (hF : Mosaic.Allowed L F) : 0 ≤ f F := by
  induction hf with
  | old hp => exact hp.sound hF
  | localize _ _ _ hc => exact mul_nonneg (sq_nonneg _) (hc _ inter_subset_right)
  | add _ _ h₁ h₂ => exact add_nonneg h₁ h₂

lemma Level.positive (hp : Level s d L h ψ) (hf : Cone s d L f) : 0 ≤ ψ f := by
  induction hf with
  | old hh => exact hp.toHalo.positive hh
  | localize c hq he hc => exact hp.table hq he c hc
  | add _ _ h₁ h₂ => rw [map_add]; exact add_nonneg h₁ h₂

def Proof (s d J L : ℕ) (b : ℝ) :=
  ∃ P, Cone s d L P ∧ ∀ F, Mosaic.Allowed L F → Quint.holes J F = b + P F

theorem Proof.sound (hp : Proof s d J L b) {F : V} (hF : F ⊆ range L)
    (hc : ∀ n, sumRep (↑F : Set ℕ) n ≤ 8) :
    b ≤ ((range J).filter (fun n => sumRep (↑F : Set ℕ) n = 0)).card := by
  obtain ⟨P,hP,he⟩ := hp
  rw [← Quint.holes_read,he _ ⟨hF,hc⟩]
  exact le_add_of_nonneg_right (hP.sound ⟨hF,hc⟩)

lemma Proof.dual (hc : Proof s d J L b) (hJ : J ≤ L)
    (hp : Level s d L h ψ) : b ≤ ∑ n ∈ range J, h n := by
  obtain ⟨P,hP,he⟩ := hc
  have hh : ψ (Quint.holes J) = ψ ((fun _ => b) + P) := hp.support he
  rw [Quint.holes,map_sum,map_add,hp.unit] at hh
  exact (le_add_of_nonneg_right (hp.positive hP)).trans (hh.symm.le.trans
    (sum_le_sum fun n hn => (hp.actual n ((mem_range.mp hn).trans_le hJ)).2))

theorem growing_no_gap (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ B : ℝ, 1 < B ∧ ∀ s d J L : ℕ,
      C*B^s*(d+17*s+41:ℝ)^2 ≤ J → J ≤ L → ∀ b, Proof s d J L b → b < η*J := by
  obtain ⟨C,hC,B,hB,h⟩ := growing hη
  refine ⟨C,hC,B,hB,fun s d J L hJ hj b hb => ?_⟩
  obtain ⟨_,_,_,hp,he⟩ := h s d
  exact (hb.dual hj (hp L)).trans_lt (he J hJ)

theorem no_gap (s d : ℕ) (hη : 0 < η) :
    ∀ᶠ J in atTop, ∀ L ≥ J, ∀ b, Proof s d J L b → b < η*J := by
  obtain ⟨_,_,_,hp,hs⟩ := feasible s d hη
  filter_upwards [hs] with J hn L hL b hb
  exact (hb.dual hL (hp L)).trans_lt hn

end Erdos749.Moment.Clasp
