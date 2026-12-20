import Erdos749.SextetGrowing

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Sextet

open Mosaic Quint Localize
variable {s d H L N J : ℕ} {h : ℕ → ℝ} {ψ : M →ₗ[ℝ] ℝ} {f : M} {b η : ℝ}

/-- Mosaic's exact cone over all L variables, augmented by the full
degree-six square cone on the first H variables. At H=L there is no
restriction on those variables. -/
inductive Cone (s d H L : ℕ) : M → Prop
  | old {P} : Mosaic.Cone s d L P → Cone s d H L P
  | square {P} : Exposure.Polynomial 6 H P → Cone s d H L (fun F => (P (range H ∩ F))^2)
  | add {P Q} : Cone s d H L P → Cone s d H L Q → Cone s d H L (P+Q)
  | scale {P} {c : ℝ} : 0 ≤ c → Cone s d H L P → Cone s d H L (c • P)

lemma Cone.sound (hf : Cone s d H L f) {F : V} (hF : Mosaic.Allowed L F) : 0 ≤ f F := by
  induction hf with
  | old hp => exact hp.sound hF
  | square _ => exact sq_nonneg _
  | add _ _ h₁ h₂ => exact add_nonneg h₁ h₂
  | scale hh _ ih => exact mul_nonneg hh ih

lemma Cone.positive (hf : Cone s d H L f) (hp : Mosaic.Level s d L h ψ)
    (hs : ∀ P : M, Exposure.Polynomial 6 H P →
      0 ≤ ψ (fun F => (P (range H ∩ F))^2)) : 0 ≤ ψ f := by
  induction hf with
  | old hh => exact hp.positive hh
  | square hh => exact hs _ hh
  | add _ _ h₁ h₂ => rw [map_add]; exact add_nonneg h₁ h₂
  | scale hh _ ih => rw [map_smul,smul_eq_mul]; exact mul_nonneg hh ih

def Proof (s d J H L : ℕ) (b : ℝ) :=
  ∃ P, Cone s d H L P ∧ ∀ F, Mosaic.Allowed L F → Quint.holes J F = b + P F

theorem Proof.sound (hp : Proof s d J H L b) {F : V} (hF : F ⊆ range L)
    (hc : ∀ n, sumRep (↑F : Set ℕ) n ≤ 8) :
    b ≤ ((range J).filter (fun n => sumRep (↑F : Set ℕ) n = 0)).card := by
  obtain ⟨P,hP,he⟩ := hp
  rw [← Quint.holes_read,he _ ⟨hF,hc⟩]
  exact le_add_of_nonneg_right (hP.sound ⟨hF,hc⟩)

lemma Proof.dual (hc : Proof s d J H L b) (hJ : J ≤ L)
    (hp : Mosaic.Level s d L h ψ)
    (hs : ∀ P : M, Exposure.Polynomial 6 H P →
      0 ≤ ψ (fun F => (P (range H ∩ F))^2)) : b ≤ ∑ n ∈ range J, h n := by
  obtain ⟨P,hP,he⟩ := hc
  have hh : ψ (Quint.holes J) = ψ ((fun _ => b) + P) := hp.support he
  rw [Quint.holes,map_sum,map_add,hp.unit] at hh
  exact (le_add_of_nonneg_right (hP.positive hp hs)).trans (hh.symm.le.trans
    (sum_le_sum fun n hn => (hp.actual n ((mem_range.mp hn).trans_le hJ)).2))

theorem growing_no_gap (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ B : ℝ, 1 < B ∧ ∀ s d J H L : ℕ,
      C*B^s*(d+17*s+23:ℝ)^2 ≤ J → C*span H^96 ≤ J →
      J ≤ L → H ≤ L → ∀ b, Proof s d J H L b → b < η*J := by
  obtain ⟨C,hC,B,hB,h⟩ := growing hη
  refine ⟨C,hC,B,hB,fun s d J H L hJ hH hj hh b hb => ?_⟩
  obtain ⟨h,ω,hw,hp,hs,he⟩ := h s d J hJ
  apply lt_of_le_of_lt (hb.dual hj (hp L) ?_) (he J le_rfl)
  intro P hP
  change 0 ≤ ω L (fun F => (P^2) (range H ∩ F))
  rw [hw H L hh]
  exact hs H hH P hP

/-- At the natural horizon the obstruction holds with no restriction
on any of the variables in a degree-six square. -/
theorem no_gap (s d : ℕ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ b, Proof s d N N N b → b < η*N := by
  obtain ⟨C,hC,B,_,hh⟩ := growing_no_gap hη
  have he : ∀ᶠ N : ℕ in atTop, C*B^s*(d+17*s+23:ℝ)^2 ≤ N :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [window hC,he] with N hN hn b hb
  exact hh _ _ _ _ _ hn hN le_rfl le_rfl b hb

end Erdos749.Moment.Sextet
