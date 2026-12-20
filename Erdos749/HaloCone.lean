import Erdos749.HaloLevel

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Halo

open Mosaic Quint Localize Sextet Zenith
variable {s d H L N J n : ℕ} {h : ℕ → ℝ} {ψ : M →ₗ[ℝ] ℝ} {f : M} {b η : ℝ}

/-- All Boolean squares through degree six, and every upper-cap quadratic
module multiplier through degree five. Any subset of a target's unordered
pairs (possibly including the diagonal) can be used. -/
inductive Cone (s d L : ℕ) : M → Prop
  | old {P} : Mosaic.Cone s d L P → Cone s d L P
  | square {P} : Exposure.Polynomial 6 L P → Cone s d L (P^2)
  | cap {P n G} : Exposure.Polynomial 5 L P → G ⊆ tray n → Cone s d L (P^2 * upper G)
  | add {P Q} : Cone s d L P → Cone s d L Q → Cone s d L (P+Q)
  | scale {P} {c : ℝ} : 0 ≤ c → Cone s d L P → Cone s d L (c • P)

lemma Cone.sound (hf : Cone s d L f) {F : V} (hF : Mosaic.Allowed L F) : 0 ≤ f F := by
  induction hf with
  | old hp => exact hp.sound hF
  | square _ => exact sq_nonneg _
  | cap _ hg => exact mul_nonneg (sq_nonneg _) ((upper_gate hg L).nonnegative F hF)
  | add _ _ h₁ h₂ => exact add_nonneg h₁ h₂
  | scale hh _ ih => exact mul_nonneg hh ih

lemma Level.positive (hp : Level s d L h ψ) (hf : Cone s d L f) : 0 ≤ ψ f := by
  induction hf with
  | old hh => exact hp.toMosaic.positive hh
  | square hh => exact hp.sixth hh
  | cap hh hg => exact hp.fifth hh _ _ hg
  | add _ _ h₁ h₂ => rw [map_add]; exact add_nonneg h₁ h₂
  | scale hh _ ih => rw [map_smul,smul_eq_mul]; exact mul_nonneg hh ih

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

end Erdos749.Moment.Halo
