import Erdos749.LowDigit
import Erdos749.LabelRadix

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Label

open Packets

variable {α β : Type} {I : Finset α} {f : α → ℕ → β}
  {A F U X : Finset ℕ} {g i j r d s N b t : ℕ}

/-!
A concrete corollary for the three-slope, two-translate quadratic
alphabet used in the packet constructions. Different coordinates may
use different primes and slope triples.
-/

lemma slope_colors {p : ℕ} [Fact p.Prime] (L : Lift.Slopes p) :
    colors ((fun n : ℕ => (n:ℤ)) '' (Lift.digit L : Set ℕ)) 6 := by
  let D (a : ZMod p) := ({Lift.traceSet a,translate (Lift.traceSet a) p} : Finset (Finset ℕ))
  refine ⟨L.T.biUnion D,?_,?_,?_⟩
  · apply card_biUnion_le.trans
    have hu (a : ZMod p) : (D a).card ≤ 2 := (card_insert_le _ _).trans (by simp)
    exact (sum_le_sum (s := L.T) fun a _ => hu a).trans
      (by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right 2 L.card)
  · intro F hF
    obtain ⟨a,ha,h⟩ := mem_biUnion.mp hF
    have hh := Lift.trace_bound (L.regular a ha a ha)
    rcases mem_insert.mp h with rfl|ht
    · exact hh
    · rw [mem_singleton.mp ht]
      exact ways_translates hh _ _
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨a,ha,hh⟩ := mem_biUnion.mp hx
    rcases mem_union.mp hh with h|h
    · exact ⟨_,mem_biUnion.mpr ⟨a,ha,mem_insert_self _ _⟩,Set.mem_image_of_mem _ h⟩
    · exact ⟨_,mem_biUnion.mpr ⟨a,ha,mem_insert_of_mem (mem_singleton_self _)⟩,
        Set.mem_image_of_mem _ h⟩

def slopeCopy (X : Finset ℕ) (r : ℕ) :=
  ∃ (A : Finset ℕ) (θ b : ℕ → ℕ), Embeds X A θ ∧ A ⊆ range (weight b r) ∧
    (∀ c ∈ range r, 0 < b c) ∧
    ∀ c ∈ range r, ∃ (p : ℕ) (_ : Fact p.Prime) (L : Lift.Slopes p),
      place b c '' (A : Set ℕ) ⊆ (fun n : ℕ => (n:ℤ)) '' (Lift.digit L : Set ℕ)

lemma slopeCopy.cover (h : slopeCopy X r) : cover X 4 r (6^r) := by
  obtain ⟨A,θ,b,he,ha,hb,hc⟩ := h
  refine colored.cover ⟨A,θ,b,he,ha,hb,?_⟩
  intro c h
  obtain ⟨p,hp,L,hu⟩ := hc c h
  exact (slope_colors L).mono hu

end Erdos749.Label
