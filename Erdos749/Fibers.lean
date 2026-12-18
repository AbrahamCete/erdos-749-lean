import Erdos749.Kernel

open Finset MeasureTheory Real
noncomputable section
namespace Erdos749

/-!
Weighted collisions of a map on a finite set. Averaging over consecutive
translates preserves the total energy *less* a separate diagonal contribution.
No assumption on the sign of the individual weights is needed.
-/

section Fibers

variable {α β : Type*} [DecidableEq β]

def mass (S : Finset α) (f : α → β) (w : α → ℝ) (b : β) :=
  ∑ x ∈ S with f x = b, w x

def collisions (S : Finset α) (f : α → β) (k : α → α → ℝ) :=
  ∑ x ∈ S, ∑ y ∈ S, if f x = f y then k x y else 0

def countAt (S : Finset α) (f : α → β) (b : β) : ℝ :=
  ((S.filter (fun x => f x = b)).card : ℝ)

lemma mass_one (S : Finset α) (f : α → β) (b : β) :
    mass S f (fun _ => 1) b = countAt S f b := by
  simp [mass, countAt]

lemma group_count {S : Finset α} {f : α → β} {T : Finset β}
    (h : ∀ x ∈ S, f x ∈ T) (g : β → ℝ) :
    (∑ x ∈ S, g (f x)) = ∑ b ∈ T, countAt S f b * g b := by
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun b _ => ?_
  simp only [countAt, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun x hx => congrArg g (mem_filter.mp hx).2

lemma collisions_group {S : Finset α} {f : α → β} {T : Finset β}
    (h : ∀ x ∈ S, f x ∈ T) (w : α → ℝ) (g : β → ℝ) :
    collisions S f (fun x y => g (f x) * (w x * w y)) =
    ∑ b ∈ T, g b * mass S f w b ^ 2 := by
  unfold collisions
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun b _ => ?_
  rw [sq, mass, Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [(mem_filter.mp hx).2, Finset.mul_sum, Finset.mul_sum, sum_filter]
  exact sum_congr rfl fun y _ => by simp only [(mem_filter.mp hx).2, eq_comm (a := b)]

lemma collisions_sq {S : Finset α} {f : α → β} {T : Finset β}
    (h : ∀ x ∈ S, f x ∈ T) (w : α → ℝ) :
    collisions S f (fun x y => w x * w y) =
    ∑ b ∈ T, mass S f w b ^ 2 := by
  simpa only [one_mul] using collisions_group h w (fun _ => 1)

lemma collisions_count {S : Finset α} {f : α → β} {T : Finset β}
    (h : ∀ x ∈ S, f x ∈ T) (g : β → ℝ) :
    collisions S f (fun x _ => g (f x)) =
    ∑ b ∈ T, g b * countAt S f b ^ 2 := by
  simpa only [mul_one, mass_one] using collisions_group h (fun _ => 1) g

lemma collisions_mono {S : Finset α} {f : α → β} {k l : α → α → ℝ}
    (h : ∀ x ∈ S, ∀ y ∈ S, f x = f y → k x y ≤ l x y) :
    collisions S f k ≤ collisions S f l := by
  exact sum_le_sum fun x hx => sum_le_sum fun y hy => by
    split_ifs with he
    · exact h x hx y hy he
    · exact le_rfl

lemma collisions_congr {S : Finset α} {f : α → β} {k l : α → α → ℝ}
    (h : ∀ x ∈ S, ∀ y ∈ S, f x = f y → k x y = l x y) :
    collisions S f k = collisions S f l :=
  le_antisymm (collisions_mono fun x hx y hy he => (h x hx y hy he).le)
    (collisions_mono fun x hx y hy he => (h x hx y hy he).ge)

end Fibers

def slide {α} (f : α → ℤ) (p : α × ℕ) := f p.1 + (p.2 : ℤ)

lemma mass_slide {α} (S : Finset α) (f : α → ℤ) (H : ℕ) (w : α → ℝ) (d : ℤ) :
    mass (S ×ˢ range H) (slide f) (fun p => w p.1) d =
    ∑ i ∈ range H, mass S f w (d - i) := by
  rw [mass, sum_filter, sum_product_right]
  refine sum_congr rfl fun i _ => ?_
  rw [mass, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  exact ite_congr (by simp only [slide, eq_sub_iff_add_eq]) (fun _ => rfl) (fun _ => rfl)

def surcharge (L : ℝ) (d : ℤ) := if d = 0 then L else (1 : ℝ)

lemma surge_sum {H : ℕ} (d : ℤ) {L : ℝ} (hL : 1 ≤ L) :
    ∑ i ∈ range H, surcharge L (d-i) ≤ H + L := by
  calc
    _ ≤ ∑ i ∈ range H, (1 + if d = (i : ℤ) then L else 0) := by
      refine sum_le_sum fun i _ => ?_
      unfold surcharge
      simp only [sub_eq_zero]
      split_ifs <;> linarith
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
      gcongr
      by_cases hd : d < 0
      · rw [sum_eq_zero (fun i _ => ite_eq_right (by omega))]
        linarith
      · have : ∀ i : ℕ, d = (i : ℤ) ↔ d.toNat = i := fun i => by omega
        simp_rw [this]
        rw [sum_ite_eq]
        split <;> linarith

lemma shift_sq {H : ℕ} (d : ℤ) (V : ℤ → ℝ) {L : ℝ} (hL : 1 ≤ L) :
    (∑ i ∈ range H, V (d-i)) ^ 2 ≤
      (H + L) * ∑ i ∈ range H, V (d-i) ^ 2 / surcharge L (d-i) := by
  have hp (k : ℤ) : 0 < surcharge L k := by unfold surcharge; split <;> linarith
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul (range H) (r := fun i => V (d-i)) (f := fun i => surcharge L (d-i))
    (g := fun i => V (d-i) ^ 2 / surcharge L (d-i))
    (fun _ _ => (hp _).le) (fun i _ => div_nonneg (sq_nonneg _) (hp _).le)
    (fun i _ => (mul_div_cancel₀ _ (hp _).ne').ge)).trans ?_
  exact mul_le_mul_of_nonneg_right (surge_sum d hL)
    (sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (hp _).le)

lemma shifted_column {α} (S : Finset α) (T : Finset ℤ) (f : α → ℤ)
    (w : α → ℝ) (i : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    ∑ d ∈ T, mass S f w (d-i) ^ 2 / surcharge L (d-i) ≤
    collisions S f (fun x y => w x * w y) - (1-1/L) * mass S f w 0 ^ 2 := by
  let U := insert 0 ((T.image (fun d => d - (i:ℤ))) ∪ S.image f)
  have hc : ∀ x ∈ S, f x ∈ U := fun x hx =>
    mem_insert_of_mem (mem_union_right _ (mem_image_of_mem f hx))
  calc
    _ = ∑ z ∈ T.image (fun d => d - (i:ℤ)), mass S f w z ^ 2 / surcharge L z := by
      rw [sum_image]
      exact fun _ _ _ _ h => sub_left_inj.mp h
    _ ≤ ∑ z ∈ U, mass S f w z ^ 2 / surcharge L z := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun z hz => mem_insert_of_mem (mem_union_left _ hz)
      intro z _ _
      apply div_nonneg (sq_nonneg _)
      unfold surcharge
      split <;> linarith
    _ = _ := by
      rw [collisions_sq hc w, ← sum_ite_eq_of_mem U 0
        (fun z => (1-1/L) * mass S f w z ^ 2) (mem_insert_self _ _), ← sum_sub_distrib]
      refine sum_congr rfl fun z _ => ?_
      unfold surcharge
      by_cases h : z = 0
      · subst z
        simp only [ite_true]
        ring
      · simp [h, Ne.symm h]

/-- For a signed sequence, the long moving mean and the isolated zero term
can both be paid for by the unaveraged square sum, to arbitrarily small loss. -/
lemma diagonal_smoothing {α} (S : Finset α) (f : α → ℤ) (w : α → ℝ)
    {L H : ℕ} (hL : 1 ≤ L) (hH : H = L^2) :
    (1-1/(L:ℝ)) * (mass S f w 0 ^ 2 +
      collisions (S ×ˢ range H) (slide f) (fun p q => w p.1 * w q.1) / (H:ℝ)^2) ≤
    collisions S f (fun x y => w x * w y) := by
  let T := (S ×ˢ range H).image (slide f)
  let E := collisions S f (fun x y => w x * w y)
  let D := mass S f w 0 ^ 2
  have hc : ∀ p ∈ S ×ˢ range H, slide f p ∈ T := fun _ h => mem_image_of_mem _ h
  have hl : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have hh : (H : ℝ) = (L:ℝ)^2 := by exact_mod_cast hH
  have pos : 0 < (L : ℝ) := by linarith
  rw [collisions_sq hc (fun p => w p.1)]
  simp_rw [mass_slide]
  let V := mass S f w
  have aux :
      ∑ d ∈ T, (∑ i ∈ range H, V (d-i)) ^ 2 ≤
        (H+(L:ℝ)) * (H * (E - (1-1/(L:ℝ)) * D)) := by
    refine (sum_le_sum (s := T) (fun d _ => shift_sq (H := H) d V hl)).trans ?_
    rw [← Finset.mul_sum, sum_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [sum_const, card_range, nsmul_eq_mul, E, D, V] using
      sum_le_sum (s := range H) fun i _ => shifted_column S T f w i hl
  let M := ∑ d ∈ T, (∑ i ∈ range H, V (d-i)) ^ 2
  have M0 : 0 ≤ M := sum_nonneg fun _ _ => sq_nonneg _
  change M ≤ _ at aux
  change (1-1/(L:ℝ)) * (D + M / (H:ℝ)^2) ≤ E
  rw [hh] at aux ⊢
  field_simp at aux ⊢
  nlinarith
end Erdos749
