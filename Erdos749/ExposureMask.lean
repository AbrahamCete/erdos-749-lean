import Erdos749.ExposureBlend
import Erdos749.ExposureProducts

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Exposure

variable {S A B : Bits} {p : ℝ} {a b u v : ℕ → ℝ} {k g : ℕ}

lemma narrow (hA : A ⊆ S) (hB : B ⊆ S) (p : ℝ) (a b : ℕ → ℝ) (T : Bits) :
    ∏ i ∈ S, factorQ p a b T A B i = ∏ i ∈ A ∪ B, factorQ p a b T A B i := by
  symm
  refine prod_subset (union_subset hA hB) fun i _ hi => ?_
  have h := not_or.mp (mt mem_union.mpr hi)
  simp [factorQ,both,single,h.1,h.2]

lemma Blend.average (z : Blend u v p) {w : Draw Bits} (hw : matchD (2*k+1) z.toss S w)
    (hA : A ⊆ S) (hB : B ⊆ S) (hc : A.card+B.card ≤ 2*k+1) :
    w.E (fun T => ∏ i ∈ S, factorQ p z.leftOnly z.rightOnly T A B i) =
      (∏ i ∈ A, u i) * (∏ i ∈ B, v i) := by
  simp_rw [narrow hA hB]
  unfold factorQ
  rw [hw.product (union_subset hA hB) ((card_union_le _ _).trans hc),
    ← both_prod (subset_union_left (s₂ := B) (s₁ := A)) subset_union_right]
  exact prod_congr rfl fun _ _ => z.mixture _ _ _

def Exact (g k : ℕ) (Z : ℝ) (u v : ℕ → ℝ) (S : Bits) (w : Draw Pair) :=
  Guard S g Z w ∧ ∀ A ⊆ S, ∀ B ⊆ S, A.card+B.card ≤ 2*k+1 →
    w.E (pairQ A B) = (∏ i ∈ A, u i) * (∏ i ∈ B, v i)

theorem mask {Z : ℝ} (z : Blend u v p) {w : Draw Bits} {P : Bits → Prop}
    (ho : w.On (fun T => T ⊆ S ∧ P T)) (hw : matchD (2*k+1) z.toss S w)
    (hi : ∀ T ⊆ S, P T → ∃ d, inside g k Z T p d) : ∃ d, Exact g k Z u v S d := by
  have hex (T : Bits) : ∃ d, T ⊆ S → P T → full g k Z S T p z.leftOnly z.rightOnly d := by
    by_cases h : T ⊆ S ∧ P T
    · obtain ⟨d,hd⟩ := hi T h.1 h.2
      obtain ⟨q,hq⟩ := outer h.1 hd (fun i _ => z.slot i)
      exact ⟨q,fun _ _ => hq⟩
    exact ⟨Draw.point (∅,∅),fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim⟩
  choose D hD using hex
  refine ⟨w.bind D,Guard.bind ho (fun _ h => (hD _ h.1 h.2).1),?_⟩
  intro A hA B hB hc
  rw [Draw.bind_E,← z.average hw hA hB hc]
  exact ho.congr fun _ h => (hD _ h.1 h.2).2 _ hA _ hB hc

end Erdos749.Moment.Exposure
