import Erdos749.Routing

open Finset MeasureTheory Real
noncomputable section
namespace Erdos749

/-- Ordered representation counts for a finite set, as real numbers. -/
def reps (F : Finset ℕ) := countAt (pairs F) total

def meanReps (F : Finset ℕ) (H : ℕ) (s : ℕ) :=
  countAt (pairs F ×ˢ range H) shifted s / (H : ℝ)

def G (F : Finset ℕ) (t : ℝ) := ∑ x ∈ F, exp (-(pt x * t))

def energy (F : Finset ℕ) (N : ℕ) :=
  ∑ s ∈ range (2*N), reps F s ^ 2 / den s

def blended (F : Finset ℕ) (N H : ℕ) :=
  ∑ s ∈ range (2*N+H), meanReps F H s ^ 2 / den s

def firstMoment (F : Finset ℕ) (N : ℕ) :=
  ∑ s ∈ range (2*N), reps F s / den s

def BoundedRep (F : Finset ℕ) (C : ℝ) := ∀ s, reps F s ≤ C

lemma reps_nn (F : Finset ℕ) (s : ℕ) : 0 ≤ reps F s := Nat.cast_nonneg _
lemma meanReps_nn (F : Finset ℕ) (H s : ℕ) : 0 ≤ meanReps F H s :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma den_ge (s : ℕ) : 1 ≤ den s := by unfold den; linarith [(Nat.cast_nonneg (α := ℝ) s)]

lemma pair_range {F : Finset ℕ} {N : ℕ} (hF : F ⊆ range N) :
    ∀ p ∈ pairs F, total p ∈ range (2*N) := by
  intro p hp
  have := mem_range.mp (hF (mem_product.mp hp).1)
  have := mem_range.mp (hF (mem_product.mp hp).2)
  rw [mem_range]
  unfold total
  omega

lemma shift_range {F : Finset ℕ} {N : ℕ} (hF : F ⊆ range N) (H : ℕ) :
    ∀ p ∈ pairs F ×ˢ range H, shifted p ∈ range (2*N+H) := by
  intro p hp
  exact mem_range.mpr (Nat.add_lt_add (mem_range.mp (pair_range hF _ (mem_product.mp hp).1))
    (mem_range.mp (mem_product.mp hp).2))

lemma sum_reps {F : Finset ℕ} {N : ℕ} (hF : F ⊆ range N) (f : ℕ → ℝ) :
    (∑ p ∈ pairs F, f (total p)) =
    ∑ s ∈ range (2*N), reps F s * f s :=
  group_count (pair_range hF) f

lemma G_sq (F : Finset ℕ) (t : ℝ) :
    G F t ^ 2 = ∑ p ∈ pairs F, exp (-(den (total p)*t)) := by
  rw [sum_product, sq, G, Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← exp_add, ← pt_total]
  congr 1
  dsimp only
  ring

lemma G_sq_eq {F : Finset ℕ} {N : ℕ} (hF : F ⊆ range N) (t : ℝ) :
    G F t ^ 2 = ∑ s ∈ range (2*N), reps F s * exp (-(den s*t)) := by
  rw [G_sq]
  exact sum_reps hF (fun k => exp (-(den k*t)))

lemma shifted_count (F : Finset ℕ) (H s : ℕ) :
    countAt (pairs F ×ˢ range H) shifted s =
    ∑ i ∈ range H, if i ≤ s then reps F (s-i) else 0 := by
  rw [← mass_one, mass, sum_filter, sum_product_right]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ≤ s
  · rw [ite_eq_left h, reps, ← mass_one, mass, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    exact ite_congr (by dsimp only [shifted]; apply propext; omega) (fun _ => rfl) (fun _ => rfl)
  · rw [ite_eq_right h]
    refine sum_eq_zero fun p _ => ?_
    exact ite_eq_right (by dsimp only [shifted]; omega)

lemma exact_energy {F : Finset ℕ} {N : ℕ} (hF : F ⊆ range N) :
    collisions (pairs F) total edge = 315 * energy F N := by
  rw [collisions_congr (l := fun p _ => 315 / den (total p))
        (fun p _ q _ h => exact_edge p q h),
      collisions_count (pair_range hF) (fun s => 315 / den s), energy, Finset.mul_sum]
  refine sum_congr rfl fun s _ => ?_
  unfold reps
  ring

lemma summable_loss (N : ℕ) :
    ∑ s ∈ range N, 1 / den s ^ 2 ≤ 1 := by
  have aux (s : ℕ) : 1 / den s ^ 2 ≤
      1 / ((s:ℝ)+1) - 1 / ((↑(s+1 : ℕ) : ℝ)+1) := by
    unfold den
    push_cast
    field_simp
    nlinarith [(Nat.cast_nonneg (α := ℝ) s)]
  apply (sum_le_sum (s := range N) fun i _ => aux i).trans
  rw [sum_range_sub' (fun s => 1 / ((s:ℝ)+1))]
  norm_num
  positivity

lemma shiftLoss_nn (H : ℕ) : 0 ≤ shiftLoss H := by unfold shiftLoss; positivity

end Erdos749
