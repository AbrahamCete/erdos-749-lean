import Erdos749.AffineEntropy

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Cube

variable {I : Type} [Fintype I] [DecidableEq I] {P : I → Finset ℕ}

/-!
A numerical four-term obstruction. In a nontrivial equality of two
positive two-term sums, no nonempty proper group of the four terms can
be rescaled by a common factor while preserving the equality.
-/

abbrev Pattern := Finset (Fin 4)

def part (g : Pattern) (a b c d : ℚ) : ℚ :=
  (if 0 ∈ g then a else 0) + (if 1 ∈ g then b else 0) -
    (if 2 ∈ g then c else 0) - (if 3 ∈ g then d else 0)

def change (g : Pattern) (j : Fin 4) (r a : ℚ) := if j ∈ g then r*a else a

lemma proper_part {g : Pattern} {a b c d : ℚ}
    (h₁ : g.Nonempty) (h₂ : g ≠ univ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : a+b=c+d) (h₃ : a ≠ c) (h₄ : a ≠ d) : part g a b c d ≠ 0 := by
  have hn : 0 ∈ g ∨ 1 ∈ g ∨ 2 ∈ g ∨ 3 ∈ g := by
    obtain ⟨i,hi⟩ := h₁
    fin_cases i <;> simp_all
  have hu : ¬(0 ∈ g ∧ 1 ∈ g ∧ 2 ∈ g ∧ 3 ∈ g) := by
    rintro ⟨ha',hb',hc',hd'⟩
    refine h₂ (eq_univ_of_forall (fun i => ?_))
    fin_cases i <;> assumption
  unfold part
  intro h
  split_ifs at h <;> grind

lemma balance {g : Pattern} {a b c d r : ℚ}
    (h₁ : g.Nonempty) (h₂ : g ≠ univ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : a+b=c+d) (h₃ : a ≠ c) (h₄ : a ≠ d)
    (hr : change g 0 r a + change g 1 r b = change g 2 r c + change g 3 r d) : r = 1 := by
  have hx (x : ℚ) (j : Fin 4) :
      change g j r x = x + (r-1)*(if j ∈ g then x else 0) := by
    by_cases h : j ∈ g <;> simp [change,h]
    ring
  simp only [hx] at hr
  have h : (r-1)*part g a b c d = 0 := by
    unfold part
    linarith only [he,hr]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (proper_part h₁ h₂ ha hb hc hd he h₃ h₄))

end Erdos749.Cube
