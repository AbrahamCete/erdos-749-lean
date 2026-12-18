import Erdos749.FourthSchedule

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Fourth

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {p q t L : ℕ} {V : Finset ℕ}

/-! A matching minimax theorem on any prescribed calendar.
All response prefixes on the upper side belong to a single Sidon set.
The lower side even permits a new response at each designated width. -/

variable {f : ℕ → ℕ}

lemma calendar.frequent (hf : calendar f) : ∃ᶠ t in atTop, t ∈ Set.range f := by
  refine frequently_atTop.mpr ?_
  intro n
  exact ⟨f n,hf.strict.id_le n,n,rfl⟩

lemma calendar.pull {P : ℕ → Prop} (hf : calendar f)
    (h : ∃ᶠ t in atTop, t ∈ Set.range f ∧ P t) : ∃ᶠ i in atTop, P (f i) := by
  refine frequently_atTop.mpr ?_
  intro n
  obtain ⟨t,ht,⟨i,rfl⟩,hp⟩ := frequently_atTop.mp h (f n)
  exact ⟨i,hf.strict.le_iff_le.mp ht,hp⟩

def sharp_on (D : Set ℕ) (f : ℕ → ℕ) :=
  ∀ d : ℕ, 0 < d → ∃ᶠ i in atTop, ∀ B : Set ℕ, (∀ n, sumRep B n ≤ 3) →
    f i^2 ≤ d*(box B (f i^4)).card →
    ∃ n : ℕ, f i^4 ≤ n ∧ n < reach d (f i) ∧
      f i < 512*d^2*mixed D (box B (f i^4)) n

theorem generic_match (hf : calendar f) :
    ∀ᶠ x in _root_.residual (Space 4),
      (∃ B : Set ℕ, (∀ n, sumRep B n ≤ 2) ∧
        (∀ N n : ℕ, mixed (sequence x) (box B N) n ^ 4 ≤ 64*N) ∧
        ∀ i, f i^2 ≤ 16*(box B (f i^4)).card) ∧ sharp_on (sequence x) f :=
  (generic_lower (le_refl 4) hf.frequent).mono
    fun x hx => ⟨on_calendar hf x.property,fun d hd => hf.pull (hx d hd)⟩

theorem matching_pair (hf : calendar f) (φ : ℕ → ℕ) :
    ∃ D B : Set ℕ, (∀ n, sumRep D n ≤ 4) ∧ (∀ n, sumRep B n ≤ 2) ∧
      (∃ᶠ X in atTop, (1:ℝ)/8 ≤ (D+D).partialDensity Set.univ X) ∧
      Flag.universal D φ ∧ sharp_on D f ∧
      (∀ i, f i^2 ≤ 16*(box B (f i^4)).card) ∧
      (∀ N n : ℕ, mixed D (box B N) n ^ 4 ≤ 64*N) ∧
      ∃ᶠ i in atTop, ∃ n : ℕ, f i^4 ≤ n ∧ n < reach 16 (f i) ∧
        f i < 131072 * mixed D (box B (f i^4)) n := by
  have hh := (generic_match hf).and (Flag.residual (le_refl 4) φ)
  obtain ⟨x,⟨⟨B,hb,hm,hs⟩,hx⟩,he,hu⟩ := (dense_of_mem_residual hh).nonempty
  refine ⟨sequence x,B,x.property,hb,he,hu,hx,hs,hm,?_⟩
  refine (hx 16 (by decide)).mono ?_
  intro i hi
  simpa only [show 512*16^2=131072 by decide] using
    hi B (fun n => (hb n).trans (by decide)) (hs i)

end Erdos749.Trap.Fourth
