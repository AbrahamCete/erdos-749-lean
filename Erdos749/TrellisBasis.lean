import Erdos749.TrellisWeight

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis

open scoped Pointwise
open Submodule Module
variable {K ι Y : Type} [Field K] [Fintype ι]
variable {w : ι → ℕ} {x : ι → Y → K} {D : ℕ}


def stencil (x : ι → Y → K) (D : ℕ) (u : ι → Fin D) : Y → K :=
  word x fun i => u i

def space (x : ι → Y → K) (D : ℕ) : Submodule K (Y → K) :=
  span K (Set.range (stencil x D))

def Reduction (x : ι → Y → K) (w : ι → ℕ) (D : ℕ) : Prop :=
  ∀ i, 0 < w i * D ∧ x i ^ D ∈ grade x w (w i * D - 1)

lemma Reduction.all (h : Reduction x w D) (s : ℕ) : grade x w s ≤ space x D := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    apply span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    by_cases small : ∀ i, a i < D
    · exact subset_span ⟨fun i => ⟨a i, small i⟩, rfl⟩
    obtain ⟨i, hi⟩ := not_forall.mp small
    let b := a - unitWord i D
    have he : unitWord i D + b = a := by
      ext j
      exact Nat.add_sub_of_le (unit_le (i := i) (not_lt.mp hi) j)
    have ea := wt_add w (unitWord i D) b
    rw [he, wt_unit] at ea
    have pos := (h i).1
    have m := grade_mul (h i).2 (grade_word (x := x) (w := w) b le_rfl)
    rw [← word_unit, ← word_add, he] at m
    exact ih _ (by omega) m

lemma Reduction.whole [Fintype Y] (h : Reduction x w D)
    (sep : ∀ y z : Y, (∀ i, x i y = x i z) → y = z) : space x D = ⊤ := by
  have hat (y : Y) (F : Finset Y) (hy : y ∉ F) :
      ∃ s f, f ∈ grade x w s ∧ f y = 1 ∧ ∀ z ∈ F, f z = 0 := by
    induction F using Finset.induction_on with
    | empty => exact ⟨0, 1, grade_one, rfl, by simp⟩
    | @insert z F hz ih =>
      simp only [mem_insert, not_or] at hy
      obtain ⟨s, f, hf, he, hfz⟩ := ih hy.2
      obtain ⟨i, hi⟩ := not_forall.mp (mt (sep y z) hy.1)
      refine ⟨w i + s, (x i y - x i z)⁻¹ • (x i * f - x i z • f),
        (grade x w _).smul_mem _ ((grade x w _).sub_mem (grade_mul (grade_var _) hf)
          ((grade x w _).smul_mem _ (mono_grade (Nat.le_add_left _ _) hf))), ?_, ?_⟩
      · simp [he, inv_mul_cancel₀ (sub_ne_zero.mpr hi)]
      · intro t ht
        rcases mem_insert.mp ht with rfl | ht
        · simp
        · simp [hfz t ht]
  have spike (y : Y) : ∃ f ∈ space x D, ∀ z, f z = if y = z then 1 else 0 := by
    obtain ⟨s, f, hf, he, hz⟩ := hat y (univ.erase y) (notMem_erase _ _)
    refine ⟨f, h.all s hf, fun z => ?_⟩
    split_ifs with h
    · exact h ▸ he
    · exact hz _ (mem_erase.mpr ⟨Ne.symm h, mem_univ _⟩)
  choose f hf he using spike
  apply eq_top_iff.mpr
  intro u _
  have hu : u = ∑ y, u y • f y := by ext; simp [he]
  rw [hu]
  exact (space x D).sum_mem fun y _ => (space x D).smul_mem _ (hf y)

/-- Weighted relations lowering a pure power in every coordinate give
an interpolation bound independent of the field and the sample. -/
theorem Reduction.bound [Fintype Y] (h : Reduction x w D)
    (sep : ∀ y z : Y, (∀ i, x i y = x i z) → y = z) :
    Fintype.card Y ≤ D ^ Fintype.card ι := by
  have sur : Function.Surjective (Fintype.linearCombination K (stencil x D)) := by
    intro f
    have hf : f ∈ space x D := (h.whole sep).symm ▸ (Submodule.mem_top : f ∈ ⊤)
    rw [space, ← Fintype.range_linearCombination] at hf
    exact hf
  simpa [finrank_pi, Fintype.card_fun] using LinearMap.finrank_le_finrank_of_surjective sur

end Erdos749.Trellis
