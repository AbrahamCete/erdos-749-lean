import Erdos749.MassWidth

open Finset Real Filter
open scoped Pointwise Classical
noncomputable section
namespace Erdos749.Width

/-!
A cover by W rectangles is precisely a nondeterministic W-way seam
between high and low digits at the chosen cut. Overlaps are allowed.
-/

def glue (i a b : ℕ) := b + 4^i * a

lemma glue_inv (i x : ℕ) : glue i (quotient i x) (residue i x) = x :=
  Nat.mod_add_div x _

lemma quotient_glue {i a b : ℕ} (h : b < 4^i) : quotient i (glue i a b) = a := by
  rw [quotient, glue, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h, zero_add]

lemma residue_glue {i a b : ℕ} (h : b < 4^i) : residue i (glue i a b) = b := by
  rw [residue, glue, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

def rectangle (i : ℕ) (X Y : Finset ℕ) :=
  (X ×ˢ Y).image (fun p => glue i p.1 p.2)

def HasCover (F : Finset ℕ) (i W : ℕ) :=
  ∃ X Y : ℕ → Finset ℕ, (∀ j < W, Y j ⊆ range (4^i)) ∧
    F = (range W).biUnion (fun j => rectangle i (X j) (Y j))

lemma row_occupancy {F X Y : Finset ℕ} {i a : ℕ} (hY : Y ⊆ range (4^i))
    (hF : rectangle i X Y ⊆ F) (ha : a ∈ X) :
    (Y.card:ℝ) ≤ countAt F (quotient i) a := by
  unfold countAt
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (glue i a) ?_ ?_
  · intro b hb
    exact mem_filter.mpr ⟨hF (mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, rfl⟩),
      quotient_glue (mem_range.mp (hY hb))⟩
  · intro b _ c _ he
    exact Nat.add_right_cancel he

lemma col_occupancy {F X Y : Finset ℕ} {i b : ℕ} (hY : Y ⊆ range (4^i))
    (hF : rectangle i X Y ⊆ F) (hb : b ∈ Y) :
    (X.card:ℝ) ≤ countAt F (residue i) b := by
  unfold countAt
  apply Nat.cast_le.mpr
  have ht := mem_range.mp (hY hb)
  refine card_le_card_of_injOn (fun a => glue i a b) ?_ ?_
  · intro a ha
    exact mem_filter.mpr ⟨hF (mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, rfl⟩),
      residue_glue ht⟩
  · intro a _ c _ he
    simpa only [quotient_glue ht] using congrArg (quotient i) he

lemma rectangle_weight {F X Y : Finset ℕ} {i : ℕ} (hY : Y ⊆ range (4^i))
    (hF : rectangle i X Y ⊆ F) :
    ∑ x ∈ rectangle i X Y, localWeight F i x ≤ 1 := by
  have h (x : ℕ) (hx : x ∈ rectangle i X Y) :
      localWeight F i x ≤ 1/((X.card:ℝ)*Y.card) := by
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    have ht := mem_range.mp (hY hb)
    have hx : 0 < (X.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,ha⟩)
    have hy : 0 < (Y.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,hb⟩)
    unfold localWeight occupancy
    dsimp only
    rw [quotient_glue ht, residue_glue ht, mul_comm (X.card:ℝ)]
    exact one_div_le_one_div_of_le (mul_pos hy hx)
      (mul_le_mul (row_occupancy hY hF ha) (col_occupancy hY hF hb) hx.le
        (Nat.cast_nonneg _))
  apply (sum_le_sum h).trans
  rw [sum_const, nsmul_eq_mul]
  have hc : ((rectangle i X Y).card:ℝ) ≤ (X.card:ℝ)*Y.card := by
    exact_mod_cast card_image_le.trans_eq (card_product X Y)
  apply (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 1/((X.card:ℝ)*Y.card))).trans
  rw [← mul_div_assoc, mul_one]
  exact div_self_le_one _

theorem cover_bounds_effective {F : Finset ℕ} {i W : ℕ} (h : HasCover F i W) :
    effective F i ≤ W := by
  obtain ⟨X,Y,hY,hF⟩ := h
  let R := fun j => rectangle i (X j) (Y j)
  have sub (j : ℕ) (hj : j ∈ range W) : R j ⊆ F := by
    rw [hF]
    exact fun _ hx => mem_biUnion.mpr ⟨j,hj,hx⟩
  calc
    _ ≤ ∑ x ∈ F, ∑ j ∈ range W, if x ∈ R j then localWeight F i x else 0 := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp (hF ▸ hx : x ∈ (range W).biUnion R)
      have hh := single_le_sum (f := fun k => if x ∈ R k then localWeight F i x else 0)
        (fun k _ => ite_nonneg (localWeight_pos i hx).le le_rfl) hj
      change x ∈ R j at hxj
      rw [ite_eq_left hxj] at hh
      exact hh
    _ ≤ ∑ _ ∈ range W, (1:ℝ) := by
      rw [sum_comm]
      refine sum_le_sum fun j hj => ?_
      rw [← sum_filter, show F.filter (· ∈ R j) = R j by
        ext x; exact mem_filter.trans (and_iff_right_of_imp fun h => sub j hj h)]
      exact rectangle_weight (hY j (mem_range.mp hj)) (sub j hj)
    _ = _ := by simp

/-- Reciprocal width budget across *all* seams, even when each cover
is made independently of the others. -/
theorem rectangular_budget {F : Finset ℕ} {m : ℕ} {C : ℝ} {w : ℕ → ℕ}
    (hF : F ⊆ range (4^m)) (hC : BoundedRep F C)
    (hw : ∀ i ≤ m, HasCover F i (w i)) :
    (F.card:ℝ) * (∑ i ∈ range (m+1), 1 / (w i:ℝ)) ≤ 6 * C * (2:ℝ)^m := by
  have hh := width_budget (w := fun i => (w i:ℝ)) (P := fun _ => F) hF
    (fun _ _ => Subset.rfl) hC (fun i hi =>
      cover_bounds_effective (hw i (Nat.lt_succ_iff.mp (mem_range.mp hi))))
  have he : ∑ i ∈ range (m+1), (F.card:ℝ)^3 / (w i:ℝ) =
      (F.card:ℝ)^3 * ∑ i ∈ range (m+1), 1 / (w i:ℝ) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [he] at hh
  rcases F.eq_empty_or_nonempty with h | h
  · have := (reps_nn F 0).trans (hC 0)
    rw [h, card_empty, Nat.cast_zero, zero_mul]
    positivity
  · apply le_of_mul_le_mul_right _ (pow_pos (Nat.cast_pos.mpr (card_pos.mpr h) :
      0 < (F.card:ℝ)) 2)
    linarith only [hh]

theorem rectangular_obstruction {F : Finset ℕ} {m W : ℕ} {C : ℝ}
    (hF : F ⊆ range (4^m)) (hC : BoundedRep F C) (hW : 0 < W)
    (hw : ∀ i ≤ m, HasCover F i W) :
    ((m:ℝ)+1) * (F.card:ℝ) ≤ 6 * C * W * (2:ℝ)^m :=
  width_lower hF hC (Nat.cast_pos.mpr hW)
    (fun i hi => cover_bounds_effective (hw i (Nat.lt_succ_iff.mp (mem_range.mp hi))))

end Erdos749.Width
