import Erdos749.Rebate

open Finset MeasureTheory Real Filter AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Angular

/-!
Add the per-fiber inequalities inside the prefix. The tail and diagonal
surcharges use the full set A, so the truncation need not preserve its
last few representation counts.
-/

variable {d : Data} {g M N : ℕ} {F : Finset ℕ} {A : Set ℕ}

lemma line_group (d : Data) (ht : ∀ p ∈ pairs F, total p ∈ range N) :
    line F d.credit = ∑ s ∈ range N, (∑ p ∈ bag F s, val d.credit (location p)) / den s := by
  rw [line,← sum_fiberwise_of_maps_to ht]
  refine sum_congr rfl fun s _ => ?_
  rw [Finset.sum_div]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

lemma full_group (d : Data) (ht : ∀ p ∈ pairs F, total p ∈ range N) :
    full d F = ∑ s ∈ range N, (∑ p ∈ bag F s, ∑ q ∈ bag F s, score d p q) / den s := by
  change collisions (pairs F) total (highEdge d) = _
  rw [collisions,← sum_fiberwise_of_maps_to ht]
  refine sum_congr rfl fun s _ => ?_
  rw [Finset.sum_div]
  refine sum_congr rfl fun p hp => ?_
  have he := (mem_filter.mp hp).2
  rw [Finset.sum_div,bag,sum_filter]
  refine sum_congr rfl fun q _ => ?_
  by_cases h : s = total q
  · rw [ite_eq_left (he.trans h),ite_eq_left h.symm,high_eq _ _ _ (he.trans h),he]; rfl
  · rw [ite_eq_right (by rwa [he]),ite_eq_right (Ne.symm h)]

lemma trunc_range (A : Set ℕ) (N : ℕ) :
    ∀ p ∈ pairs (box A (N/2)), total p ∈ range N :=
  fun p hp => range_mono (show 2*(N/2) ≤ N by omega) (pair_range (box_range _ _) p hp)

lemma trunc_moment (A : Set ℕ) (N : ℕ) (f : ℝ → ℝ) (hz : f 0 = 0) :
    ∑ s ∈ range (2*(N/2)), f (reps (box A (N/2)) s) / den s =
      ∑ s ∈ range N, f (reps (box A (N/2)) s) / den s := by
  apply sum_subset (range_mono (by omega))
  intro s _ hs
  have he : bag (box A (N/2)) s = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    exact hs (he ▸ pair_range (box_range A (N/2)) p hp)
  have hh : reps (box A (N/2)) s = 0 := by
    change ((bag (box A (N/2)) s).card:ℝ) = 0
    rw [he]; simp
  rw [hh,hz,zero_div]

lemma finite_lower (h : d.Limited g M) (A : Set ℕ) (N : ℕ) :
    (d.scale:ℝ) * (beta g * firstMoment (box A (N/2)) (N/2) -
      energy (box A (N/2)) (N/2)) ≤
    line (box A (N/2)) d.credit - full d (box A (N/2)) +
      (d.scale:ℝ) * fees A g N / M + central d g * E A N := by
  rw [firstMoment,energy,trunc_moment A N (fun r => r) rfl,
    trunc_moment A N (fun r => r^2) (by norm_num),
    line_group d (trunc_range A N),full_group d (trunc_range A N),fees,E]
  rw [Finset.mul_sum (a := beta g), ← sum_sub_distrib, Finset.mul_sum,Finset.mul_sum,
    Finset.sum_div (a := (M:ℝ)), Finset.mul_sum,← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  let F := box A (N/2)
  have hs : ∀ a ∈ F, a ∈ A := fun _ ha => (mem_box.mp ha).2
  have hm := rebate_total h.valid hs s
  have ht := split_correction h (bag F s) (k := sumRep A s)
    (Nat.cast_le (α := ℝ) |>.mp (reps_le A s (N/2)))
  have hh := hm.trans (add_le_add_left (add_le_add_right ht _) _)
  rw [← mul_div_assoc,← sub_div,← mul_div_assoc,
      ← sub_div,← mul_div_assoc,div_right_comm (d.scale * excess g (sumRep A s) : ℝ),
      ← add_div,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right hh (den_pos _).le

end Erdos749.Angular
