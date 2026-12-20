import Erdos749.DualMean
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
The crossed-row matrix after averaging over independent marks is positive
semidefinite. The Gram vectors are Pascal rows shifted by the first degree.
There is no bound on degree or on the number of rows.
-/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Angular.Dual

def col (D i j t : ℕ) := if D ≤ i+t then (i+j).choose (i+t-D) else 0

lemma col_reflect {D i j t : ℕ} (ht : t ≤ D+j) :
    col D i j t = (i+j).choose (D+j-t) := by
  unfold col
  split
  · rw [← Nat.choose_symm (show D+j-t ≤ i+j by omega)]
    congr 1
    omega
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

lemma vandermonde {D i j k l : ℕ} (hi : i ≤ D) (hl : l ≤ D) :
    (i+j+(k+l)).choose (i+l) = ∑ t ∈ range (2*D+1), col D i j t * col D k l t := by
  let s := (range (2*D+1)).filter fun t => D ≤ i+t ∧ t ≤ D+l
  rw [Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsub : s ⊆ range (2*D+1) := filter_subset _ _
  refine Eq.trans ?_ (sum_subset (f := fun t => col D i j t * col D k l t) hsub ?_)
  · refine sum_bij' (fun a _ => a + D - i) (fun t _ => t + i - D) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [s, mem_filter, mem_range] at *
      omega
    · intro t ht
      simp only [s, mem_filter, mem_range] at *
      omega
    · intro a _
      omega
    · intro t ht
      simp only [s, mem_filter] at ht
      omega
    · intro a ha
      simp only [mem_range] at ha
      rw [col_reflect (i := k) (j := l) (t := a+D-i) (by omega),
        col, ite_eq_left (by omega), show i+(a+D-i)-D = a by omega,
        show D+l-(a+D-i) = i+l-a by omega]
  · intro t ht hts
    simp only [s, mem_filter, ht, true_and] at hts
    by_cases h : D ≤ i+t
    · have h' : D+l < t := by omega
      unfold col
      rw [ite_eq_left (show D ≤ k+t by omega), Nat.choose_eq_zero_of_lt
        (show k+l < k+t-D by omega), mul_zero]
    · rw [col, ite_eq_right h, zero_mul]

def coeff (a : Term) : ℝ := a.2.2 * (oddProd a.1:ℝ) * oddProd a.2.1
def feature (D : ℕ) (a : Term) (t : ℕ) : ℝ := coeff a * col D a.1 a.2.1 t

lemma entry (a b : Term) :
    (coef a b:ℝ) * (expect (sym a.1 b.2.1) * expect (sym a.2.1 b.1)) =
    coeff a * coeff b * ((deg a + deg b).choose (a.1+b.2.1):ℝ) := by
  have he := Nat.add_choose_mul_factorial_mul_factorial (a.2.1+b.1) (a.1+b.2.1)
  rw [show a.2.1 + b.1 + (a.1 + b.2.1) = deg a + deg b by unfold deg; omega] at he
  rw [coef, ← he]
  push_cast
  unfold coeff
  calc
    _ = ((deg a + deg b).choose (a.1+b.2.1):ℝ) * a.2.2 * b.2.2 *
      (((a.1+b.2.1).factorial:ℝ) * expect (sym a.1 b.2.1)) *
      (((a.2.1+b.1).factorial:ℝ) * expect (sym a.2.1 b.1)) := by ring
    _ = _ := by rw [moment, moment]; ring

lemma feature_entry (a b : Term) {D : ℕ} (ha : deg a ≤ D) (hb : deg b ≤ D) :
    (coef a b:ℝ) * (expect (sym a.1 b.2.1) * expect (sym a.2.1 b.1)) =
    ∑ t ∈ range (2*D+1), feature D a t * feature D b t := by
  unfold deg at ha hb
  rw [entry, deg, deg, vandermonde (i := a.1) (l := b.2.1) (D := D) (by omega) (by omega)]
  push_cast
  rw [Finset.mul_sum]
  exact sum_congr rfl fun t _ => by unfold feature; ring

lemma agg_congr {α : Type} (l : List α) {f g : α → ℝ} (h : ∀ a ∈ l, f a = g a) :
    agg l f = agg l g := by
  unfold agg
  rw [List.map_congr_left h]

lemma agg_finset {α : Type} (l : List α) (s : Finset ℕ) (f : α → ℕ → ℝ) :
    (agg l fun a => ∑ i ∈ s, f a i) = ∑ i ∈ s, agg l fun a => f a i := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [agg_cons, ih, sum_add_distrib]

theorem gram (w : Row) (D : ℕ) (hd : ∀ a ∈ w, deg a ≤ D) :
    joint (rowGrid w) = ∑ t ∈ range (2*D+1), (agg w fun a => feature D a t)^2 := by
  simp only [rowGrid, joint_sum, joint_mul, joint_tensor]
  calc
    _ = agg w (fun a => agg w fun b =>
        ∑ t ∈ range (2*D+1), feature D a t * feature D b t) := by
      exact agg_congr w fun a ha => agg_congr w fun b hb => feature_entry a b (hd a ha) (hd b hb)
    _ = _ := by
      simp only [agg_finset, mul_agg, agg_mul, sq]

theorem joint_row (w : Row) : 0 ≤ joint (rowGrid w) := by
  rw [gram w (w.toFinset.sup deg) (fun a ha => le_sup (f := deg) (List.mem_toFinset.mpr ha))]
  exact sum_nonneg fun _ _ => sq_nonneg _

end Erdos749.Angular.Dual
