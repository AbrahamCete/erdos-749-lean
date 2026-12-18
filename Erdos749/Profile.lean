import Erdos749.Smoothing

open Finset MeasureTheory Real Filter
open scoped Classical
noncomputable section
namespace Erdos749.Angular

/-!
Continuous angular profiles. The shape variables are independent of
the lengths of the two representations, recorded by r and t.
-/

def posn (p : Pair) := pt p.1 / den (total p)
def angle (x : ℝ) := (x-(1-x))^2

lemma posn_mem (p : Pair) : posn p ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (by linarith [pt_ge p.1]) (den_pos _).le, (div_le_iff₀ (den_pos _)).mpr
    (by linarith [pt_total p, pt_ge p.2])⟩

lemma complement (p : Pair) : 1 - posn p = pt p.2 / den (total p) := by
  unfold posn; linarith only [pair_one p]

lemma posn_angle (p : Pair) : angle (posn p) = location p := by
  rw [angle, complement]; rfl

def shape (w : Row) (x y r t : ℝ) :=
  let m := (r+t)/2
  average (form w) (r*x/m) (t*(1-y)/m) (t*y/m) (r*(1-x)/m) / m

def grids (l : List P) (x y : ℝ) := agg l fun p => val p (angle x) * val p (angle y)

def profile (d : Data) (x y r t : ℝ) :=
  ((agg d.high fun w => shape w x y r t) + grids d.product x y / (√r * √t)) -
  ((agg d.low fun w => shape w x y r t) + (d.a : ℝ)^2 +
    grids (d.affine.map Prod.fst) x y / (r*t))

lemma shape_match (w : Row) (x y : ℝ) :
    shape w x y 1 1 = onGrid (rowGrid w) (angle x) (angle y) := by
  have hh := grid_exact w x (1-y) y (1-x) (by ring) (by ring)
  rw [sub_sq_comm (1-y) y] at hh
  simpa [shape, angle, show ((1:ℝ)+1)/2=1 by norm_num] using hh.symm

lemma margin {d : Data} {g : ℕ} (hc : d.Valid g) (p q : Pair) :
    1 ≤ profile d (posn p) (posn q) 1 1 := by
  have hi := hc.strict _ (location_mem p) _ (location_mem q)
  simp only [profile,shape_match,grids,one_mul,Real.sqrt_one,div_one,posn_angle,
    agg,List.map_map,Function.comp_def]
  norm_num [Data.residual,Data.kernel,Data.floorKernel,onGrid,val,agg] at hi
  linarith only [hi]

lemma norm_avg (w : Row) (x y u v : ℝ) :
    average (cooked w) x y u v =
    let m := mid x y u v
    average (form w) (x/m) (y/m) (u/m) (v/m) / m := by
  have h₁ : mid v y u x = mid x y u v := by unfold mid; ring
  have h₂ : mid x u y v = mid x y u v := by unfold mid; ring
  have h₃ : mid v u y x = mid x y u v := by unfold mid; ring
  simp only [average, cooked, h₁, h₂, h₃]; ring

def ratio (p : Pair) (s : ℝ) := den (total p) / s

lemma scaled_shape (w : Row) (p q : Pair) {s : ℝ} (hs : 0 < s) :
    shape w (posn p) (posn q) (ratio p s) (ratio q s) = (pulse w).edge p q * s := by
  let m := mid (pt p.1) (pt q.2) (pt q.1) (pt p.2)
  have he : (ratio p s + ratio q s) / 2 = m/s := by
    unfold ratio m mid
    rw [← add_div, ← pt_total, ← pt_total]; ring
  have hp := den_pos (total p)
  have hq := den_pos (total q)
  have hm : 0 < m := by unfold m mid; linarith [pt_ge p.1, pt_ge p.2, pt_ge q.1, pt_ge q.2]
  change shape _ _ _ _ _ = average (cooked w) (pt p.1) (pt q.2) (pt q.1) (pt p.2) * s
  rw [norm_avg]
  simp only [shape, he, complement]
  change _ = average (form w) _ _ _ _ / m * s
  unfold ratio posn
  rw [div_div_eq_mul_div, mul_div_right_comm]
  congr 2
  all_goals field_simp
  rfl

lemma scaled_product (l : P) (p q : Pair) {s : ℝ} (hs : 0 < s) :
    val l (angle (posn p)) * val l (angle (posn q)) / (√(ratio p s) * √(ratio q s)) =
      rowProduct l p q * s := by
  rw [posn_angle,posn_angle,rowProduct,ratio,ratio,Real.sqrt_div (den_pos _).le,
    Real.sqrt_div (den_pos _).le,div_mul_div_comm, ← sq,sq_sqrt hs.le,div_mul_div_comm]
  field_simp

lemma scaled_affine (l : P) (p q : Shift) :
    val l (angle (posn p.1)) * val l (angle (posn q.1)) /
      (ratio p.1 (den (shifted p)) * ratio q.1 (den (shifted p))) =
      rowAffine l p q * den (shifted p) := by
  have h := den_pos (shifted p)
  have h₁ := den_pos (total p.1)
  have h₂ := den_pos (total q.1)
  rw [posn_angle,posn_angle,rowAffine,ratio,ratio]
  field_simp

lemma agg_div (α : Type) (l : List α) (f : α → ℝ) (r : ℝ) :
    agg l f / r = agg l fun a => f a / r := by
  simp only [div_eq_mul_inv,agg_mul]

lemma scaled_profile (d : Data) (p q : Shift) :
    profile d (posn p.1) (posn q.1) (ratio p.1 (den (shifted p))) (ratio q.1 (den (shifted p))) =
    (carry (highEdge d) p q - lowEdge d p q) * den (shifted p) := by
  have hs := den_pos (shifted p)
  have h (x y : ℝ) : grids (d.affine.map Prod.fst) x y =
      agg d.affine fun l => val l.1 (angle x) * val l.1 (angle y) := by
    simp [grids,agg,Function.comp_def]
  rw [profile,h]
  simp only [grids,agg_div,scaled_shape _ _ _ hs,scaled_product _ _ _ hs,scaled_affine,
    carry,highEdge,lowEdge,agg_mul,rowOne]
  field_simp

end Erdos749.Angular
