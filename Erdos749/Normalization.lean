import Erdos749.Stochastic

open Finset Real Filter
open scoped Pointwise Classical
noncomputable section
namespace Erdos749.Width

/-!
Normalize the incidence matrix and repeat each row and column by its
degree. The resulting square matrix is doubly stochastic, of squared
Hilbert-Schmidt norm equal to the effective width.
-/

def mix (i x y : ℕ) := glue i (quotient i x) (residue i y)

def entry (F : Finset ℕ) (i : ℕ) (f : ℕ → ℝ) (x y : ℕ) :=
  if mix i x y ∈ F then f (mix i x y) else 0

lemma mix_hi (i x y : ℕ) : quotient i (mix i x y) = quotient i x :=
  quotient_glue (Nat.mod_lt _ (by positivity))

lemma mix_lo (i x y : ℕ) : residue i (mix i x y) = residue i y :=
  residue_glue (Nat.mod_lt _ (by positivity))

lemma mix_iff (i x y z : ℕ) :
    mix i x y = z ↔ quotient i z = quotient i x ∧ residue i z = residue i y := by
  constructor
  · rintro rfl
    exact ⟨mix_hi _ _ _,mix_lo _ _ _⟩
  · rintro ⟨h₁,h₂⟩
    rw [mix, ← h₁, ← h₂, glue_inv]

lemma expand_entry (F : Finset ℕ) (i : ℕ) (f : ℕ → ℝ) (x y : ℕ) :
    entry F i f x y =
    ∑ z ∈ F, if quotient i z = quotient i x ∧ residue i z = residue i y then f z else 0 := by
  simp only [← mix_iff, sum_ite_eq, entry]

lemma entry_row (F : Finset ℕ) (i : ℕ) (f : ℕ → ℝ) (x : ℕ) :
    ∑ y ∈ F, entry F i f x y = ∑ z ∈ F with quotient i z = quotient i x,
      occupancy F (residue i) z * f z := by
  simp_rw [expand_entry]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : quotient i z = quotient i x
  · simp only [h, true_and, ite_true, eq_comm (a := residue i z)]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  · simp [h]

lemma entry_col (F : Finset ℕ) (i : ℕ) (f : ℕ → ℝ) (y : ℕ) :
    ∑ x ∈ F, entry F i f x y = ∑ z ∈ F with residue i z = residue i y,
      occupancy F (quotient i) z * f z := by
  simp_rw [expand_entry]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : residue i z = residue i y
  · simp only [h, and_true, ite_true, eq_comm (a := quotient i z)]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  · simp [h]

lemma normalize_fiber {F : Finset ℕ} (f g : ℕ → ℕ) {x : ℕ} (hx : x ∈ F) :
    ∑ z ∈ F with f z = f x, occupancy F g z *
      (1 / (occupancy F f z * occupancy F g z)) = 1 := by
  have hh : 0 < occupancy F f x := occupancy_pos f hx
  calc
    _ = ∑ _ ∈ F.filter (fun z => f z = f x), 1 / occupancy F f x := by
      refine sum_congr rfl fun z hz => ?_
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      have ha : occupancy F f z = occupancy F f x := by rw [occupancy, occupancy, he]
      rw [ha]
      have := occupancy_pos g hz
      field_simp
    _ = _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_one_div_cancel hh.ne'

lemma normalized_row {F : Finset ℕ} (i : ℕ) {x : ℕ} (hx : x ∈ F) :
    ∑ y ∈ F, entry F i (localWeight F i) x y = 1 := by
  rw [entry_row]
  exact normalize_fiber (quotient i) (residue i) hx

lemma normalized_col {F : Finset ℕ} (i : ℕ) {y : ℕ} (hy : y ∈ F) :
    ∑ x ∈ F, entry F i (localWeight F i) x y = 1 := by
  rw [entry_col]
  simp only [localWeight, mul_comm (occupancy F (quotient i) _) (occupancy F (residue i) _)]
  exact normalize_fiber (residue i) (quotient i) hy

lemma squared_entries (F : Finset ℕ) (i : ℕ) :
    ∑ x ∈ F, ∑ y ∈ F, (entry F i (localWeight F i) x y)^2 = effective F i := by
  have hh (x y : ℕ) : (entry F i (localWeight F i) x y)^2 =
      entry F i (fun z => localWeight F i z ^ 2) x y := by
    unfold entry
    split <;> simp
  simp_rw [hh, entry_row, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun z hz => ?_
  simp only [eq_comm (a := quotient i z)]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  change occupancy F (quotient i) z * (occupancy F (residue i) z * _) = _
  have := occupancy_pos (residue i) hz
  have := occupancy_pos (quotient i) hz
  unfold localWeight
  field_simp

def normalized (F : Finset ℕ) (i : ℕ) : Matrix F F ℝ :=
  Matrix.of (fun x y => entry F i (localWeight F i) x y)

lemma effective_le_normalized (F : Finset ℕ) (i : ℕ) :
    effective F i ≤ ((normalized F i).rank:ℝ) := by
  have hn : ∀ x y, 0 ≤ normalized F i x y := by
    intro x y
    rw [normalized, Matrix.of_apply, entry]
    split
    next h => exact (localWeight_pos _ h).le
    · exact le_rfl
  have hr : ∀ x, ∑ y, normalized F i x y = 1 := by
    intro x
    simpa [normalized, Finset.sum_attach] using normalized_row i x.property
  have hc : ∀ y, ∑ x, normalized F i x y = 1 := by
    intro y
    exact (F.sum_attach (fun x => entry F i (localWeight F i) x y)).trans
      (normalized_col i y.property)
  apply le_trans _ (stochastic_rank hn hr hc)
  have hw (x : F) : ∑ y, normalized F i x y ^ 2 =
      ∑ y ∈ F, entry F i (localWeight F i) x y ^ 2 :=
    F.sum_attach (fun y => entry F i (localWeight F i) x y ^ 2)
  simp_rw [hw]
  rw [← squared_entries F i]
  exact le_of_eq (F.sum_attach (fun x => ∑ y ∈ F, entry F i (localWeight F i) x y ^ 2)).symm

/-- Ordinary real rank of the cut's 0-1 incidence matrix. Empty rows
and columns are omitted (they never affect rank). -/
def incidence (F : Finset ℕ) (i : ℕ) :
    Matrix (F.image (quotient i)) (F.image (residue i)) ℝ :=
  Matrix.of (fun a b => if glue i a b ∈ F then (1:ℝ) else 0)

def cutRank (F : Finset ℕ) (i : ℕ) := (incidence F i).rank

theorem effective_le_rank (F : Finset ℕ) (i : ℕ) :
    effective F i ≤ (cutRank F i : ℝ) := by
  let r : F → F.image (quotient i) :=
    fun x => ⟨quotient i x,mem_image_of_mem _ x.property⟩
  let c : F → F.image (residue i) :=
    fun x => ⟨residue i x,mem_image_of_mem _ x.property⟩
  let M := (incidence F i).submatrix r c
  let L : F → ℝ := fun x => 1 / occupancy F (quotient i) x
  let R : F → ℝ := fun x => 1 / occupancy F (residue i) x
  have he : normalized F i = Matrix.diagonal L * M * Matrix.diagonal R := by
    ext x y
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    change entry F i (localWeight F i) x y =
      L x * (if mix i x y ∈ F then 1 else 0) * R y
    unfold entry
    split
    · simp only [localWeight, L, R, occupancy, mix_hi, mix_lo]
      ring
    · simp
  apply (effective_le_normalized F i).trans
  rw [he, cutRank]
  exact Nat.cast_le.mpr ((Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_right _ _).trans (Matrix.rank_submatrix_le _ _ _)))

end Erdos749.Width
