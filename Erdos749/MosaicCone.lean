import Erdos749.MosaicLevel

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Mosaic

/-!
A fixed number of entire target patterns and arbitrary vertex bits
may now enter *each summand*, independently of the number of summands.
Even nonnegativity on the globally capped domain suffices. -/

open Exposure
variable {n N L s d : ℕ} {h : ℕ → ℝ} {ψ : M →ₗ[ℝ] ℝ} {f : M} {b η : ℝ}

inductive Cone (s d L : ℕ) : M → Prop
  | old {P} : Quint.Cone L P → Cone s d L P
  | patch {T B P} : T ⊆ range L → T.card ≤ s → B ⊆ range L → B.card ≤ d →
      Observes L T B P → (∀ F, Allowed L F → 0 ≤ P F) → Cone s d L P
  | add {P Q} : Cone s d L P → Cone s d L Q → Cone s d L (P+Q)
  | scale {P} {c : ℝ} : 0 ≤ c → Cone s d L P → Cone s d L (c • P)

lemma Cone.sound (hf : Cone s d L f) {F : V} (hF : Allowed L F) : 0 ≤ f F := by
  induction hf with
  | old hp => exact hp.sound hF.1 hF.2
  | patch _ _ _ _ _ hh => exact hh F hF
  | add _ _ h₁ h₂ => exact add_nonneg h₁ h₂
  | scale hh _ ih => exact mul_nonneg hh ih

lemma Level.positive (hp : Level s d L h ψ) (hf : Cone s d L f) : 0 ≤ ψ f := by
  induction hf with
  | old hh => exact hp.quint hh
  | patch ht hs hb hd hf hh =>
    obtain ⟨_,hv,he⟩ := hp.patch _ ht hs _ hb hd
    rw [he _ hf]
    exact hv _ hh
  | add _ _ h₁ h₂ => rw [map_add]; exact add_nonneg h₁ h₂
  | scale hh _ ih => rw [map_smul,smul_eq_mul]; exact mul_nonneg hh ih

def Proof (s d N L : ℕ) (b : ℝ) :=
  ∃ P, Cone s d L P ∧ ∀ F, Allowed L F → Quint.holes N F = b + P F

theorem Proof.sound (hp : Proof s d N L b) {F : V} (hF : F ⊆ range L)
    (hc : ∀ n, sumRep (↑F : Set ℕ) n ≤ 8) :
    b ≤ ((range N).filter (fun n => sumRep (↑F : Set ℕ) n = 0)).card := by
  obtain ⟨P,hP,he⟩ := hp
  rw [← Quint.holes_read,he _ ⟨hF,hc⟩]
  exact le_add_of_nonneg_right (hP.sound ⟨hF,hc⟩)

lemma Proof.dual (hc : Proof s d N L b) (hN : N ≤ L) (hp : Level s d L h ψ) :
    b ≤ ∑ n ∈ range N, h n := by
  obtain ⟨P,hP,he⟩ := hc
  have hh : ψ (Quint.holes N) = ψ ((fun _ => b) + P) := hp.support he
  rw [Quint.holes,map_sum,map_add,hp.unit] at hh
  exact (le_add_of_nonneg_right (hp.positive hP)).trans (hh.symm.le.trans
    (sum_le_sum fun n hn => (hp.actual n ((mem_range.mp hn).trans_le hN)).2))

theorem no_gap (s d : ℕ) (hη : 0 < η) :
    ∀ᶠ N in atTop, ∀ L ≥ N, ∀ b, Proof s d N L b → b < η*N := by
  obtain ⟨_,_,_,hp,hs⟩ := feasible s d hη
  filter_upwards [hs] with N hn L hL b hb
  exact (hb.dual hL (hp L)).trans_lt hn

/-- No positive density gap even when the hierarchy orders can grow:
one may take logarithmically many whole targets and polynomially
many individual vertex bits, or O(√N) bits at fixed target order. -/
theorem growing_no_gap (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ B : ℝ, 1 < B ∧ ∀ s d N L : ℕ, C*B^s*(d+17*s+9:ℝ)^2 ≤ N →
      N ≤ L → ∀ b, Proof s d N L b → b < η*N := by
  obtain ⟨C,hC,B,hB,h⟩ := growing hη
  refine ⟨C,hC,B,hB,fun s d N L hN hL b hb => ?_⟩
  obtain ⟨_,_,_,hp,hs⟩ := h s d
  exact (hb.dual hL (hp L)).trans_lt (hs N hN)

end Erdos749.Moment.Mosaic
