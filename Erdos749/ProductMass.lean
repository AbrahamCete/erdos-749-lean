import Erdos749.Conditional

open Finset Real Filter Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Width.Blocks

variable {F G : Finset ℕ} {q t i : ℕ}

/-!
A finite information inequality. The chain rule is a telescoping product
of integer occupancies. Applying log(z) ≤ z−1 once per block suffices.
-/

theorem chain {x : ℕ} (hx : x ∈ F) (q t : ℕ) :
    (F.card:ℝ) * weight F q t x *
        (∏ i ∈ range t, (F.card:ℝ) * densityRatio F q i x) =
      occupancy F (lo q t) x := by
  induction t with
  | zero => simp [weight,occupancy,countAt,lo,Nat.mod_one]
  | succ t ih =>
    have hm := card_pos_real (show F.Nonempty from ⟨x,hx⟩)
    have h₁ := occupancy_pos (lo q t) hx
    have h₂ := occupancy_pos (part q t) hx
    rw [prod_range_succ,weight,prod_range_succ]
    change (F.card:ℝ)*(weight F q t x*(occupancy F (part q t) x/F.card)) *
      ((∏ i ∈ range t, (F.card:ℝ) * densityRatio F q i x) *
        ((F.card:ℝ)*densityRatio F q t x)) = _
    rw [densityRatio]
    field_simp
    linarith only [congrArg (fun z => z * occupancy F (lo q (t+1)) x) ih]

lemma last_cell (hg : F ⊆ range (q^t)) {x : ℕ} (hx : x ∈ F) :
    occupancy F (lo q t) x = 1 := by
  have he : F.filter (fun y => lo q t y = lo q t x) = {x} := by
    ext y
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hy,h⟩
      simpa only [lo,Nat.mod_eq_of_lt (mem_range.mp (hg hy)),
        Nat.mod_eq_of_lt (mem_range.mp (hg hx))] using h
    · rintro rfl
      exact ⟨hx,rfl⟩
  rw [occupancy,countAt,he,card_singleton,Nat.cast_one]

lemma log_cost {f : ℕ → ℝ} (h : F.Nonempty) (hf : ∀ x ∈ F, 0 < f x)
    {D : ℝ} (hd : ∑ x ∈ F, f x ≤ D) :
    ∑ x ∈ F, log ((F.card:ℝ)*f x / D) ≤ 0 := by
  have hp := card_pos_real h
  have hD := (sum_pos hf h).trans_le hd
  calc
    _ ≤ ∑ x ∈ F, ((F.card:ℝ)*f x / D - 1) :=
      sum_le_sum fun x hx => log_le_sub_one_of_pos (div_pos (mul_pos hp (hf x hx)) hD)
    _ ≤ 0 := by
      rw [sum_sub_distrib,← Finset.sum_div,← Finset.mul_sum,sum_const,nsmul_eq_mul,
        mul_one,sub_nonpos,div_le_iff₀ hD]
      exact mul_le_mul_of_nonneg_left hd hp.le

/-- The probability of independently resampling the blocks and landing
back in F is at least the reciprocal product of the effective widths. -/
theorem mass_floor (h : F.Nonempty) (hg : F ⊆ range (q^t)) :
    1 ≤ mass F q t F * ∏ i ∈ range t, information F q i := by
  let d := mass F q t F
  let f := fun i x => (F.card:ℝ)*densityRatio F q i x/information F q i
  have hm := card_pos_real h
  have hd : 0 < d := mass_pos h q t
  have hp (i) (x) (hx : x ∈ F) : 0 < f i x :=
    div_pos (mul_pos hm (ratio_pos hx q i)) (info_pos h q i)
  have hc : ∑ x ∈ F, (log ((F.card:ℝ) * weight F q t x / d) +
      ∑ i ∈ range t, log (f i x)) ≤ 0 := by
    rw [sum_add_distrib,sum_comm (s := F) (t := range t)]
    exact add_nonpos (log_cost h (fun x hx => w_pos hx q t) le_rfl)
      (sum_nonpos fun i _ => log_cost h (fun x hx => ratio_pos hx q i) (conditional_bound F q i))
  obtain ⟨x,hx,hb⟩ := exists_le_of_sum_le h (hc.trans_eq (sum_const_zero (s := F)).symm)
  let a := (F.card:ℝ) * weight F q t x / d
  have ha : 0 < a := div_pos (mul_pos hm (w_pos hx _ _)) hd
  have hb' : a * (∏ i ∈ range t, f i x) ≤ 1 := by
    have hr : 0 < ∏ i ∈ range t, f i x := prod_pos fun i _ => hp i x hx
    rw [← log_nonpos_iff (mul_pos ha hr).le,log_mul ha.ne' hr.ne',
      log_prod (fun i _ => (hp i x hx).ne')]
    exact hb
  unfold a f at hb'
  rw [prod_div_distrib,div_mul_div_comm,chain hx,last_cell hg hx] at hb'
  have hw : 0 < ∏ i ∈ range t, information F q i := prod_pos fun i _ => info_pos h q i
  rw [div_le_iff₀ (mul_pos hd hw),one_mul] at hb'
  exact hb'

end Erdos749.Width.Blocks
