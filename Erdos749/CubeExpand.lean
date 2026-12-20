import Erdos749.FibreCubes

/-! Interpolate a large fibre from its small subfibres. The cost of
retaining U is at most 2^(# erased); it does not depend on # retained. -/

open Finset
noncomputable section
namespace Erdos749.Moment

def alt (f : Finset ℕ → ℝ) (W : Finset ℕ) :=
  ∑ U ∈ W.powerset, (-1:ℝ)^U.card * f U

lemma alt_step (f : Finset ℕ → ℝ) {i : ℕ} {W : Finset ℕ} (h : i ∉ W) :
    alt f (insert i W) = alt f W - alt (fun U => f (insert i U)) W := by
  unfold alt
  rw [sum_powerset_insert h, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun U hu => ?_
  have hi : i ∉ U := fun ht => h (mem_powerset.mp hu ht)
  rw [card_insert_of_notMem hi, pow_succ]
  ring

lemma alt_twice (B : Finset ℕ) (f : Finset ℕ → ℝ) : alt (alt f) B = f B := by
  induction B using Finset.induction_on generalizing f with
  | empty => simp [alt]
  | @insert i B hi ih =>
    rw [alt_step _ hi, ih]
    have he : alt (fun U => alt f (insert i U)) B =
        alt (alt f) B - alt (alt (fun U => f (insert i U))) B := by
      unfold alt at *
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun U hu => ?_
      rw [← mul_sub]
      exact congrArg (_ * ·) (alt_step f (fun ht => hi (mem_powerset.mp hu ht)))
    rw [he, ih, ih]
    ring

lemma supersets (U B : Finset ℕ) :
    (B.powerset.filter fun W => U ⊆ W).card ≤ 2^(B \ U).card := by
  rw [← card_powerset]
  apply card_le_card_of_injOn (fun W => W \ U)
  · intro W hw
    obtain ⟨hb,_⟩ := mem_filter.mp hw
    exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp hb) (Subset.refl _))
  · intro W hw V hv he
    have := (mem_filter.mp hw).2
    have := (mem_filter.mp hv).2
    change W \ U = V \ U at he
    ext x
    have hh := congrArg (fun s : Finset ℕ => x ∈ s) he
    simp only [mem_sdiff] at hh
    grind

lemma interpolate {d : ℕ} {B : Finset ℕ} {f : Finset ℕ → ℝ}
    (h : ∀ W ⊆ B, d < W.card → alt f W = 0) :
    |f B| ≤ ∑ U ∈ B.powerset, if U.card ≤ d then 2^(B \ U).card * |f U| else 0 := by
  calc
    _ = |alt (alt f) B| := by rw [alt_twice]
    _ ≤ ∑ W ∈ B.powerset, |(-1:ℝ)^W.card * alt f W| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ W ∈ B.powerset, ∑ U ∈ B.powerset,
          if U ⊆ W then (if U.card ≤ d then |f U| else 0) else 0 := by
      refine sum_le_sum fun W hw => ?_
      have hb := mem_powerset.mp hw
      by_cases hh : W.card ≤ d
      · have he : B.powerset.filter (fun U => U ⊆ W) = W.powerset := by
          ext U
          simp only [mem_filter,mem_powerset]
          exact and_iff_right_of_imp fun hu => hu.trans hb
        rw [← sum_filter, he, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        apply le_trans (abs_sum_le_sum_abs _ _)
        refine sum_le_sum fun U hu => ?_
        simp [show U.card ≤ d from (card_le_card (mem_powerset.mp hu)).trans hh]
      · rw [h W hb (by omega),mul_zero,abs_zero]
        exact sum_nonneg fun U _ => by split_ifs <;> positivity
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun U _ => ?_
      rw [← sum_filter, sum_const,nsmul_eq_mul]
      split
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast supersets U B) (abs_nonneg _)
      · simp

lemma lower_interpolate {d : ℕ} {B : Finset ℕ} {f : Finset ℕ → ℝ}
    (hb : d < B.card) (h : ∀ W ⊆ B, d < W.card → alt f W = 0) :
    |f ∅| ≤ ∑ U ∈ B.powerset, if 0 < U.card ∧ U.card ≤ d+1 then |f U| else 0 := by
  obtain ⟨W,hw,he⟩ := exists_subset_card_eq hb
  have hh := h W hw (by omega)
  unfold alt at hh
  rw [← add_sum_erase _ _ (empty_mem_powerset W)] at hh
  simp only [card_empty,pow_zero,one_mul] at hh
  rw [eq_neg_of_add_eq_zero_left hh, abs_neg]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  apply sum_le_sum_of_injOn id (Set.injOn_id _) ?_ ?_ ?_
  · simpa only [image_id] using (erase_subset ∅ W.powerset).trans (powerset_mono.mpr hw)
  · intro U hu
    obtain ⟨hn,hU⟩ := mem_erase.mp hu
    have hp : 0 < U.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
    have hle : U.card ≤ d+1 := (card_le_card (mem_powerset.mp hU)).trans_eq he
    simp [hp,hle]
  · intro U _ _; split <;> positivity

end Erdos749.Moment
