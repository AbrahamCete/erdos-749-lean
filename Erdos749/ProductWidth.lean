import Erdos749.DigitAtom

open Finset Real Filter Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Width.Blocks

variable {F G : Finset ℕ} {q t i : ℕ}

/-!
A multiplicative width obstruction. Unlike a count of the cuts, this
uses the cap recursively and needs only a fixed number of boundaries.
The base q is arbitrary.
-/

variable {C : ℝ}

lemma initial_info (h : F.Nonempty) (q : ℕ) : information F q 0 = 1 := by
  have he (x) (hx : x ∈ F) : occupancy F (hi q 0) x = 1 := by
    have hh : F.filter (fun y => hi q 0 y = hi q 0 x) = {x} := by
      ext y
      simp only [mem_filter,hi,pow_zero,Nat.div_one,mem_singleton]
      exact ⟨fun h => h.2,by rintro rfl; exact ⟨hx,rfl⟩⟩
    simp only [occupancy,countAt,hh,card_singleton,Nat.cast_one]
  have hl (x) : occupancy F (lo q 0) x = F.card := by
    simp [occupancy,countAt,lo,Nat.mod_one]
  calc
    _ = ∑ _x ∈ F, 1/(F.card:ℝ) :=
      sum_congr rfl fun x hx => by rw [he x hx,hl,one_mul]
    _ = 1 := by rw [sum_const,nsmul_eq_mul,mul_one_div_cancel (card_pos_real h).ne']

lemma range_prod_le {f g : ℕ → ℝ} (hf : ∀ i < t, 0 ≤ f i) (h : ∀ i < t, f i ≤ g i) :
    ∏ i ∈ range t, f i ≤ ∏ i ∈ range t, g i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [prod_range_succ,prod_range_succ]
    exact mul_le_mul (ih (fun i hi => hf i (by omega)) (fun i hi => h i (by omega)))
      (h t (by omega)) (hf t (by omega)) (prod_nonneg fun i hi =>
        (hf i (by have := mem_range.mp hi; omega)).trans (h i (by have := mem_range.mp hi; omega)))

theorem product_budget (hq : 0 < q) (hf : F ⊆ range (q^(t+1)))
    (hc : BoundedRep F C) (hC : C < (2:ℝ)^(t+1)) :
    (F.card:ℝ)^2 ≤ 4*(q:ℝ)^t*C *
      (2 * ∏ i ∈ range t, information F q (i+1)) ^ (2^(t+1):ℕ) := by
  have hn : 0 ≤ C := (show 0 ≤ reps F 0 from Nat.cast_nonneg _).trans (hc 0)
  rcases F.eq_empty_or_nonempty with h | h
  · rw [h,card_empty,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0)]
    apply mul_nonneg (by positivity)
    rw [pow_succ',pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  let M := mass F q (t+1) F
  let W := ∏ i ∈ range t, information F q (i+1)
  let k := (2^(t+1):ℕ)
  have hw : 0 < W := prod_pos fun i _ => info_pos h _ _
  have hx := mass_floor h hf
  rw [prod_range_succ',initial_info h,mul_one] at hx
  have hl : 1 ≤ (M/2)*(2*W) := by
    rw [show (M/2)*(2*W) = M*W by ring]
    exact hx
  have hu : (M/2)^k * (F.card:ℝ)^2 ≤ 4*(q:ℝ)^t*C :=
    mass_moment h (by omega) hq hf hc hC
  calc
    _ ≤ ((M/2)*(2*W))^k * (F.card:ℝ)^2 :=
      le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hl)
    _ = ((M/2)^k * (F.card:ℝ)^2) * (2*W)^k := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hu (by positivity)

/-- At t interior cuts replacing the effective width by any upper bound
is legitimate, including the real rank or a rectangle-cover number. -/
theorem product_majorant (h : F.Nonempty) (hq : 0 < q) (hf : F ⊆ range (q^(t+1)))
    (hc : BoundedRep F C) (hC : C < (2:ℝ)^(t+1)) {w : ℕ → ℝ}
    (hw : ∀ i < t, information F q (i+1) ≤ w i) :
    (F.card:ℝ)^2 ≤ 4*(q:ℝ)^t*C * (2 * ∏ i ∈ range t, w i) ^ (2^(t+1):ℕ) := by
  have hn : 0 ≤ C := (show 0 ≤ reps F 0 from Nat.cast_nonneg _).trans (hc 0)
  refine (product_budget hq hf hc hC).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply pow_le_pow_left₀ (mul_nonneg (by norm_num)
    (prod_nonneg fun i _ => (info_pos h q (i+1)).le))
  exact mul_le_mul_of_nonneg_left
    (range_prod_le (fun i _ => (info_pos h q (i+1)).le) hw) (by norm_num)

theorem product_rank {s : ℕ} (h : F.Nonempty) (hf : F ⊆ range (4^(s*(t+1))))
    (hc : BoundedRep F C) (hC : C < (2:ℝ)^(t+1)) :
    (F.card:ℝ)^2 ≤ 4*((4:ℝ)^s)^t*C *
      (2 * ∏ i ∈ range t, (cutRank F (s*(i+1)):ℝ)) ^ (2^(t+1):ℕ) := by
  rw [pow_mul] at hf
  have hh (i) (_hi : i < t) : information F (4^s) (i+1) ≤ (cutRank F (s*(i+1)):ℝ) :=
    (info_base _ _ _).trans_le (effective_le_rank _ _)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using product_majorant h (by positivity) hf hc hC hh

end Erdos749.Width.Blocks
