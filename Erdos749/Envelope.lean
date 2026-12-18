import Erdos749.Bridge

open Finset MeasureTheory Real Filter
open scoped Classical
noncomputable section
namespace Erdos749.Angular

/-!
Explicit budgets: the affine squares are tested against constants in
the shifted sum fibers. The two kinds of squared terms are kept separate.
-/

def affCost (d : Data) : ℝ := agg d.affine fun l => (l.2:ℝ)^2
def affLine (d : Data) (F : Finset ℕ) := agg d.affine fun l => 2 * (l.2:ℝ) * line F l.1
def fine (d : Data) (F : Finset ℕ) := agg d.diag fun w => (pulse w).diagTerm F

lemma cost_eq (d : Data) : (d.cost:ℝ) = (d.b:ℝ)^2 + affCost d := by
  simp [Data.cost,affCost,agg,sq,Function.comp_def]

lemma weight_eq (d : Data) :
    (d.weight:ℝ) = agg d.diag fun w => (rowMean w:ℝ)^2 := by
  simp [Data.weight,agg,sq,Function.comp_def]

lemma line_comb {α : Type} (F : Finset ℕ) (l : List α) (f : α → P) :
    line F (sumP l f) = agg l fun a => line F (f a) := by
  induction l with
  | nil => simp [sumP,line,val]
  | cons a l ih =>
    rw [sumP_cons, agg_cons, ← ih]
    simp [line,add_div,sum_add_distrib]

lemma aff_lines (d : Data) (F : Finset ℕ) :
    line F (sumP d.affine fun p => times (2*p.2) p.1) = affLine d F := by
  rw [line_comb]
  simp [affLine,line, ← mul_div_assoc, Finset.mul_sum]

lemma credit_line {F : Finset ℕ} {N : ℕ} (hF : F ⊆ range N) (d : Data) :
    line F d.credit = bigDiag d F - fine d F +
    (d.weight + 2*(d.a:ℝ)*d.b) * firstMoment F N + affLine d F := by
  have hc : ∑ p ∈ pairs F, (1:ℝ) / den (total p) = firstMoment F N := by
    rw [sum_reps hF (fun s => 1/den s)]
    simp [firstMoment,div_eq_mul_inv]
  unfold bigDiag fine
  simp_rw [diag_eq]
  rw [← line_comb, ← line_comb, ← aff_lines, ← hc]
  simp only [line,Data.credit,val_plus,val_times,Int.cast_neg,Int.cast_one,neg_one_mul,val,
    mul_zero,add_zero,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Finset.mul_sum,← sum_sub_distrib,
    ← sum_add_distrib]
  exact sum_congr rfl fun p _ => by ring

lemma low_expand (d : Data) (F : Finset ℕ) (H : ℕ) :
    blur F H (lowEdge d) = (agg d.low fun w => smooth F H (pulse w).edge) +
      (d.a:ℝ)^2 * blur F H rowOne + agg d.affine fun l => blur F H (rowAffine l.1) := by
  change _ = (agg d.low fun w => blur F H (carry (pulse w).edge)) + _ + _
  rw [← map_edges, ← map_edges, ← smul_eq_mul, ← map_smul, ← map_add, ← map_add]
  rfl

theorem affine_lower {F : Finset ℕ} {N H K : ℕ} (hF : F ⊆ range N)
    (hf : Above F K) (hk : K ≤ N) (hp : 0 < H) (d : Data) :
    (d.a:ℝ)^2 * blended F N H + affLine d F ≤
      blur F H (lowEdge d) + affCost d * width K (2*N+H) := by
  have hh : affLine d F ≤ (agg d.affine fun l => blur F H (rowAffine l.1)) +
      affCost d * width K (2*N+H) := by
    rw [affCost, ← agg_mul, ← agg_add]
    exact agg_mono _ fun l => blur_affine hF hf hk hp l.1 l.2
  rw [low_expand, blur_one hF]
  linarith only [hh, agg_nonneg d.low _ fun w => smooth_nonneg w F H]

theorem envelope {d : Data} {g : ℕ} (h : d.Valid g)
    {L H : ℕ} (hL : 4 ≤ L) (hH : H = L^2) :
    ∃ C : ℝ, ∀ {F : Finset ℕ} {K N : ℕ}, F ⊆ range N → Above F K → K ≤ N →
      (1-u L) * (bigDiag d F + (d.a:ℝ)^2 * blended F N H + affLine d F) ≤
        full d F + affCost d * width K (2*N+H) + C := by
  have hp : 0 < H := by rw [hH]; positivity
  obtain ⟨C,hC⟩ := shift_price h H
  refine ⟨(1-u L)*C,?_⟩
  intro F K N hF hf hk
  have ha := affine_lower hF hf hk hp d
  have hm := smooth_raw d F (show 1 ≤ L by omega) hH
  have ht := hC F
  have hu : 0 ≤ 1 - u L := by linarith [u_le hL]
  have hu' : 0 ≤ affCost d := agg_nonneg _ _ fun _ => sq_nonneg _
  have hx : 0 ≤ width K (2*N+H) := width_nn (by omega)
  linarith only [hm,mul_le_mul_of_nonneg_left ha hu,mul_le_mul_of_nonneg_left ht hu,
    mul_nonneg (u_pos (by omega : 0 < L)).le (mul_nonneg hu' hx)]

end Erdos749.Angular
