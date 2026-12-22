import Erdos749.TideOutliers

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise ComplexConjugate
noncomputable section
namespace Erdos749.Tide

variable {a b d i j k l m n N M P D L T K C : ℕ} {A : Set ℕ} {c u v : ℝ}
variable {B η : ℝ}

theorem amplitude (hn : ¬ erdos_749) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (A : Set ℕ) (c : ℝ) (C : ℕ), 0 < c →
      Broad A c → (∀ t, sumRep A t ≤ C) →
      ∀ (B : ℝ) (D : ℕ), 0 ≤ B → 0 < D →
        ∃ᶠ N in atTop, δ*c^2*N^2 < storm A B D N := by
  obtain ⟨δ,hδ,hh⟩ := escape hn
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro A c C hc hb hm B D hB hD
  by_contra ht
  have he := dodge hB (by positivity : 0 < δ/2*c^2) hD
    ((not_frequently.mp ht).mono fun _ h => le_of_not_gt h)
  rw [show 2*(δ/2*c^2) = δ*c^2 by ring] at he
  obtain ⟨d,hd,hs⟩ := he
  obtain ⟨_,hl,hu⟩ := ((hh A c C hc hb hm d hd).and_eventually hs).exists
  exact hl.not_ge hu

theorem Regular.broad (h : Regular A c) (hc : 0 < c) : Broad A (c^2/128) := by
  rw [show c^2/128 = (c/4)^2/8 by ring]
  exact (h.macro hc).broad (by positivity)

theorem Regular.forces (h : Regular A c) (hc : 0 < c) (hm : ∀ t, sumRep A t ≤ C)
    (ht : Tight A) : erdos_749 :=
  coherent (by positivity : 0 < c^2/128) (h.broad hc) ht hm

theorem white (h : Regular A c) (hc : 0 < c) (hm : ∀ t, sumRep A t ≤ C)
    (hb : 0 ≤ B) (hd : 0 < D) (hw : Diffuse A B D) : erdos_749 :=
  h.forces hc hm (hw.tight hb hd)

/-- If #749 fails, the same positive proportion of the fourth-moment
scale must escape *every* fixed major-arc plus white-noise budget.
It does not suffice just to have a single large coefficient. -/
theorem tempest (hn : ¬ erdos_749) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (A : Set ℕ) (c : ℝ) (C : ℕ), 0 < c →
      Regular A c → (∀ t, sumRep A t ≤ C) →
      ∀ (B : ℝ) (D : ℕ), 0 ≤ B → 0 < D →
        ∃ᶠ N in atTop, δ*c^4*N^2 < storm A B D N := by
  obtain ⟨δ,hδ,hh⟩ := amplitude hn
  refine ⟨δ/128^2,by positivity,?_⟩
  intro A c C hc hr hm B D hB hD
  rw [show δ/128^2*c^4 = δ*(c^2/128)^2 by ring]
  exact hh A _ C (by positivity) (hr.broad hc) hm B D hB hD

end Erdos749.Tide
