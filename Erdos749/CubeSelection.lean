import Erdos749.CubeMass

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Cube

variable {I : Type} [Fintype I] {P : I → Finset ℕ}

/-!
Choose all generators at once by a union bound. The proof pays for
a collision using its active columns only, so the estimate is uniform
in the dimension of the multiplicative cube.
-/

lemma union_choice {w : I → ℕ} (hw : ∀ i, 1 < w i) (hP : ∀ i, 0 < (P i).card)
    (ht : ∑ i, (15:ℝ)/w i < log 2) (B : (I → Pattern) → Finset (Choice P))
    (hB : ∀ f, (B f).card * loss w f ≤ Fintype.card (Choice P)) :
    ∃ x : Choice P, ∀ f : I → Pattern, f ≠ (fun _ => ∅) → x ∉ B f := by
  let F := univ.erase (fun _ : I => (∅ : Pattern))
  let C := (Fintype.card (Choice P):ℝ)
  have hc : 0 < C := by
    have hpos : 0 < Fintype.card (Choice P) := by
      rw [Fintype.card_pi]
      apply prod_pos
      intro i _
      rw [Fintype.card_coe]
      exact hP i
    unfold C
    exact_mod_cast hpos
  have hh (f : I → Pattern) : ((B f).card:ℝ) ≤ C*((loss w f):ℝ)⁻¹ := by
    have hl : 0 < loss w f := prod_pos fun i _ => penalty_pos hw f i
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    unfold C
    exact_mod_cast hB f
  have he : (((F.biUnion B).card:ℕ):ℝ) < C := by
    refine (show ((F.biUnion B).card:ℝ) ≤
      ∑ f ∈ F, ((B f).card:ℝ) by exact_mod_cast card_biUnion_le).trans_lt ?_
    refine (sum_le_sum (fun f _ => hh f)).trans_lt ?_
    rw [← mul_sum]
    exact mul_lt_of_lt_one_right hc (pattern_mass ht)
  by_contra! h
  have hu : univ ⊆ F.biUnion B := by
    intro x _
    obtain ⟨f,hf,hx⟩ := h x
    exact mem_biUnion.mpr ⟨f,mem_erase.mpr ⟨hf,mem_univ _⟩,hx⟩
  have hd := card_le_card hu
  rw [card_univ] at hd
  exact he.not_ge (Nat.cast_le.mpr hd)

theorem finite_choice (hp : Pools P) {w : I → ℕ} (hw : ∀ i, 1 < w i)
    (hP : ∀ i, w i ^ 16 ≤ (P i).card) (ht : ∑ i, (15:ℝ)/w i < log 2) :
    ∃ x : Choice P, ∀ f : I → Pattern, ¬ Bad x f := by
  have hn (i : I) : 0 < (P i).card := (pow_pos (lt_trans (by decide : 0 < 1) (hw i)) 16).trans_le (hP i)
  obtain ⟨x,hx⟩ := union_choice hw hn ht (forbidden P) (bad_count hp hw hP)
  refine ⟨x,?_⟩
  intro f hf
  have hb := bad_reduced hp hf
  have hne : reduced f ≠ (fun _ => ∅) := by
    intro hh
    exact hb.2.1 (by simp [entry,row,hh])
  exact hx _ hne (mem_filter.mpr ⟨mem_univ _,hb,reduced_proper f⟩)

end Erdos749.Cube
