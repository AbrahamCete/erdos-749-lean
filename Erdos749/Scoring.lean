import Erdos749.RowWave
import Erdos749.Uniform

open Finset MeasureTheory Real Filter
open scoped Classical
noncomputable section
namespace Erdos749.Angular

/-!
Linear functionals of ordered pairs. The factor 1/(s+2) has
already been included in the unshifted and shifted edge kernels.
-/

abbrev Shift := Pair × ℕ
abbrev Edge := Pair → Pair → ℝ
abbrev Wide := Shift → Shift → ℝ

def line (F : Finset ℕ) (l : P) :=
  ∑ p ∈ pairs F, val l (location p) / den (total p)

def raw (F : Finset ℕ) : Edge →ₗ[ℝ] ℝ where
  toFun := collisions (pairs F) total
  map_add' _ _ := by simp [collisions, ite_add_ite, ← sum_add_distrib]
  map_smul' _ _ := by simp [collisions, Finset.mul_sum, mul_ite]

def blur (F : Finset ℕ) (H : ℕ) : Wide →ₗ[ℝ] ℝ where
  toFun k := collisions (pairs F ×ˢ range H) shifted k / (H:ℝ)^2
  map_add' _ _ := by simp [collisions, ite_add_ite, ← add_div, ← sum_add_distrib]
  map_smul' _ _ := by simp [collisions, Finset.mul_sum, mul_ite, ← mul_div_assoc]

def carry (k : Edge) : Wide := fun p q => k p.1 q.1

def smooth (F : Finset ℕ) (H : ℕ) : Edge →ₗ[ℝ] ℝ where
  toFun k := blur F H (carry k)
  map_add' _ _ := map_add _ _ _
  map_smul' r x := map_smul (blur F H) r (carry x)

def rowProduct (l : P) : Edge := fun p q =>
  (val l (location p) / √(den (total p))) * (val l (location q) / √(den (total q)))

def rowAffine (l : P) : Wide := fun p q =>
  den (shifted p) * ((val l (location p.1) / den (total p.1)) *
    (val l (location q.1) / den (total q.1)))

def rowOne : Wide := fun p _ => 1 / den (shifted p)

def highEdge (d : Data) : Edge := fun p q =>
  (agg d.high fun w => (pulse w).edge p q) + agg d.product fun l => rowProduct l p q

def lowEdge (d : Data) : Wide := fun p q =>
  (agg d.low fun w => (pulse w).edge p.1 q.1) + (d.a : ℝ)^2 * rowOne p q +
    agg d.affine fun l => rowAffine l.1 p q

def full (d : Data) (F : Finset ℕ) := raw F (highEdge d)

lemma high_eq (d : Data) (p q : Pair) (h : total p = total q) :
    highEdge d p q = onGrid d.kernel (location p) (location q) / den (total p) := by
  simp only [highEdge, row_edge _ _ _ h, Data.kernel, grid_plus, grid_sum, grid_tensor]
  rw [add_div]
  congr 1
  · simp only [div_eq_mul_inv, agg_mul]
  · have H (l) : rowProduct l p q =
        val l (location p) * val l (location q) / den (total p) := by
      unfold rowProduct
      rw [h, div_mul_div_comm, ← sq, sq_sqrt (den_pos _).le]
    simp only [H, div_eq_mul_inv, agg_mul]

lemma swap_sum (F : Finset ℕ) (f : Pair → ℝ) :
    ∑ p ∈ pairs F, f p.swap = ∑ p ∈ pairs F, f p := by
  rw [sum_product, sum_product, sum_comm]
  rfl

theorem diag_eq (F : Finset ℕ) (w : Row) :
    (pulse w).diagTerm F = line F (rowDiag w) := by
  let k (p : Pair) := cooked w (pt p.1) (pt p.1) (pt p.2) (pt p.2)
  have he : (pulse w).diagTerm F = ∑ p ∈ pairs F, k p := by
    unfold Pulse.diagTerm
    simp only [Pulse.diagonal, sq, Finset.sum_mul, Finset.mul_sum]
    change (∫ t, ∑ i ∈ F, ∑ j ∈ F, (pulse w).amp (j,j) t * (pulse w).amp (i,i) t ∂ray) = _
    rw [integral_finsetSum F (fun i _ => integrable_finsetSum F fun j _ =>
      (pulse w).amp_int (j,j) (i,i)), sum_product, sum_comm (f := fun i j => k (i,j))]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum F (fun j _ => (pulse w).amp_int (j,j) (i,i))]
    exact sum_congr rfl fun j _ => (pulse w).amp_integral (j,j) (i,i)
  have h (p : Pair) : val (rowDiag w) (location p) / den (total p) = (k p + k p.swap)/2 := by
    rw [location, diag_exact _ _ _ (pair_one p)]
    have hi := pt_total p
    have hu : mid (pt p.1) (pt p.1) (pt p.2) (pt p.2) = den (total p) := by
      unfold mid; linarith
    have hv : mid (pt p.2) (pt p.2) (pt p.1) (pt p.1) = den (total p) := by
      unfold mid; linarith
    simp only [k, Prod.swap, cooked, hu, hv]
    ring
  simp_rw [he, line, h, ← Finset.sum_div, sum_add_distrib, swap_sum]
  ring

lemma smooth_nonneg (w : Row) (F : Finset ℕ) (H : ℕ) :
    0 ≤ smooth F H (pulse w).edge := by
  change 0 ≤ collisions (pairs F ×ˢ range H) shifted (fun p q => (pulse w).edge p.1 q.1) / (H:ℝ)^2
  apply div_nonneg _ (sq_nonneg _)
  rw [← Pulse.shifted_coupling, ← ((pulse w).integrate_collisions
    (pairs F ×ˢ range H) (slide gap) Prod.fst).2]
  apply integral_nonneg
  intro t
  dsimp only [Pi.zero_apply]
  rw [collisions_sq (S := pairs F ×ˢ range H) (f := slide gap)
    (fun p hp => mem_image_of_mem (slide gap) hp) (fun p => (pulse w).amp p.1 t)]
  exact sum_nonneg fun _ _ => sq_nonneg _

end Erdos749.Angular
