import Erdos749.DigitMass

open Finset Real Filter
open scoped Pointwise Classical
noncomputable section
namespace Erdos749.Width

/-!
A two-sided incidence estimate for the row and column decompositions
of a cut. Effective width is the sum of reciprocal degree-products.
-/

def occupancy (F : Finset ℕ) (f : ℕ → ℕ) (x : ℕ) := countAt F f (f x)

lemma occupancy_pos {F : Finset ℕ} (f : ℕ → ℕ) {x : ℕ} (hx : x ∈ F) :
    0 < occupancy F f x := by
  unfold occupancy countAt
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨x, mem_filter.mpr ⟨hx,rfl⟩⟩)

def localWeight (F : Finset ℕ) (i x : ℕ) :=
  1 / (occupancy F (quotient i) x * occupancy F (residue i) x)

def effective (F : Finset ℕ) (i : ℕ) := ∑ x ∈ F, localWeight F i x

lemma localWeight_pos {F : Finset ℕ} (i : ℕ) {x : ℕ} (hx : x ∈ F) :
    0 < localWeight F i x :=
  one_div_pos.mpr (mul_pos (occupancy_pos _ hx) (occupancy_pos _ hx))

lemma amgm {a b c : ℝ} (hc : 0 ≤ c) (hab : 0 ≤ a+b) :
    27*a*b*c ≤ (a+b+c)^3 := by
  have hh : 0 ≤ 4*(a+b)+c := by linarith
  linarith only [mul_nonneg (sq_nonneg (a+b-2*c)) hh, mul_nonneg hc (sq_nonneg (a-b))]

lemma three_factors {F : Finset ℕ} (f g h : ℕ → ℝ)
    (hf : ∀ x ∈ F, 0 < f x) (hg : ∀ x ∈ F, 0 < g x) (hh : ∀ x ∈ F, 0 < h x)
    (hp : ∀ x ∈ F, f x * g x * h x = 1) :
    (F.card:ℝ)^3 ≤ (∑ x ∈ F, f x) * (∑ x ∈ F, g x) * (∑ x ∈ F, h x) := by
  rcases F.eq_empty_or_nonempty with h₀ | h₀
  · simp [h₀]
  let a := ∑ x ∈ F, f x
  let b := ∑ x ∈ F, g x
  let c := ∑ x ∈ F, h x
  let m := (F.card:ℝ)
  have ha : 0 < a := sum_pos hf h₀
  have hb : 0 < b := sum_pos hg h₀
  have hc : 0 < c := sum_pos hh h₀
  have hm : 0 < m := Nat.cast_pos.mpr (card_pos.mpr h₀)
  have hs : (∑ x ∈ F, (f x / a + g x / b + h x / c)) ≤ ∑ _ ∈ F, 3 / m := by
    rw [sum_add_distrib, sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div,
      sum_const, nsmul_eq_mul]
    change a/a + b/b + c/c ≤ m*(3/m)
    rw [div_self ha.ne', div_self hb.ne', div_self hc.ne']
    field_simp
    norm_num
  obtain ⟨x,hx,hx'⟩ := exists_le_of_sum_le h₀ hs
  have h₁ := hf x hx
  have h₂ := hg x hx
  have h₃ := hh x hx
  have he := (amgm (a := f x / a) (b := g x / b) (c := h x / c)
    (by positivity) (by positivity)).trans (pow_le_pow_left₀ (by positivity) hx' 3)
  field_simp at he
  change m^3 ≤ a*b*c
  linarith only [he, congrArg (fun z => z * m^3) (hp x hx)]

theorem width_mass (F : Finset ℕ) (i : ℕ) :
    (F.card:ℝ)^3 ≤ same F (quotient i) * same F (residue i) * effective F i := by
  refine three_factors (occupancy F (quotient i)) (occupancy F (residue i)) (localWeight F i)
    (fun _ hx => occupancy_pos _ hx) (fun _ hx => occupancy_pos _ hx)
    (fun _ hx => localWeight_pos i hx) ?_
  intro x hx
  unfold localWeight
  exact mul_one_div_cancel (mul_pos (occupancy_pos _ hx) (occupancy_pos _ hx)).ne'

lemma width_cut (F : Finset ℕ) {m i : ℕ} (hi : i ≤ m) :
    2 * ((F.card:ℝ)^3 / effective F i) ≤ (2:ℝ)^m *
      ((same F (quotient i) / 2^i)^2 + (same F (residue i) / 2^(m-i))^2) := by
  have h₁ : (F.card:ℝ)^3 / effective F i ≤ same F (quotient i) * same F (residue i) := by
    rcases F.eq_empty_or_nonempty with h | h
    · simp [h, same]
    · have hp : 0 < effective F i := sum_pos (fun _ hx => localWeight_pos i hx) h
      exact (div_le_iff₀ hp).mpr (width_mass F i)
  have hid : (2:ℝ)^m * (same F (quotient i) / 2^i) * (same F (residue i) / 2^(m-i)) =
      same F (quotient i) * same F (residue i) := by
    rw [show (2:ℝ)^m = 2^i * 2^(m-i) by rw [← pow_add, Nat.add_sub_of_le hi]]
    field_simp
  have h₂ := mul_nonneg (show (0:ℝ) ≤ 2^m by positivity)
    (sq_nonneg (same F (quotient i)/2^i - same F (residue i)/2^(m-i)))
  linarith only [h₁, hid, h₂]

/-- The selected subfamily P i may depend on the cut. In particular,
deleting a fixed fraction separately at each cut does not evade the bound. -/
theorem effective_budget {F : Finset ℕ} {P : ℕ → Finset ℕ} {m : ℕ}
    (hF : F ⊆ range (4^m)) (hP : ∀ i ∈ range (m+1), P i ⊆ F) :
    ∑ i ∈ range (m+1), ((P i).card:ℝ)^3 / effective (P i) i ≤
      6 * (2:ℝ)^m * addEnergy F := by
  have hh := sum_le_sum (s := range (m+1))
    (fun i hi => width_cut (P i) (m := m) (i := i) (Nat.lt_succ_iff.mp (mem_range.mp hi)))
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_add_distrib] at hh
  have hr := mul_le_mul_of_nonneg_left (row_frame hP) (show (0:ℝ) ≤ 2^m by positivity)
  have hc := mul_le_mul_of_nonneg_left (column_frame hF hP) (show (0:ℝ) ≤ 2^m by positivity)
  linarith only [hh, hr, hc]

theorem width_budget {F : Finset ℕ} {P : ℕ → Finset ℕ} {m : ℕ} {C : ℝ} {w : ℕ → ℝ}
    (hF : F ⊆ range (4^m)) (hP : ∀ i ∈ range (m+1), P i ⊆ F) (hC : BoundedRep F C)
    (hw : ∀ i ∈ range (m+1), effective (P i) i ≤ w i) :
    ∑ i ∈ range (m+1), ((P i).card:ℝ)^3 / w i ≤
      6 * (2:ℝ)^m * (C * (F.card:ℝ)^2) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (addEnergy_le hC) (by positivity))
  apply le_trans _ (effective_budget hF hP)
  refine sum_le_sum fun i hi => ?_
  rcases (P i).eq_empty_or_nonempty with h | h
  · simp [h]
  · exact div_le_div_of_nonneg_left (by positivity)
      (sum_pos (fun _ hx => localWeight_pos i hx) h) (hw i hi)

theorem width_lower {F : Finset ℕ} {m : ℕ} {C W : ℝ} (hF : F ⊆ range (4^m))
    (hC : BoundedRep F C) (hW : 0 < W) (hw : ∀ i ∈ range (m+1), effective F i ≤ W) :
    ((m:ℝ)+1) * (F.card:ℝ) ≤ 6 * C * W * (2:ℝ)^m := by
  have hh := width_budget (w := fun _ => W) (P := fun _ => F) hF
    (fun _ _ => Subset.rfl) hC hw
  rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one, ← mul_div_assoc,
    div_le_iff₀ hW] at hh
  rcases F.eq_empty_or_nonempty with h | h
  · have := (reps_nn F 0).trans (hC 0)
    rw [h, card_empty, Nat.cast_zero, mul_zero]
    positivity
  · apply le_of_mul_le_mul_right _ (pow_pos (Nat.cast_pos.mpr (card_pos.mpr h) :
      0 < (F.card:ℝ)) 2)
    linarith only [hh]

end Erdos749.Width
