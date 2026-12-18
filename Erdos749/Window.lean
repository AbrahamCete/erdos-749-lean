import Erdos749.Scoring

open Finset MeasureTheory Real Filter
open scoped Classical
noncomputable section
namespace Erdos749.Angular

/-!
Logarithmic localization. Both endpoints may move. No implicit
constant in this argument depends on either endpoint.
-/

def width (K N : ℕ) := log (pt N) - log (pt K)

def Above (F : Finset ℕ) (K : ℕ) : Prop := ∀ a ∈ F, K ≤ a

variable {N K : ℕ} {F : Finset ℕ}

lemma width_nn (h : K ≤ N) : 0 ≤ width K N :=
  sub_nonneg.mpr (log_le_log (pt_pos K) (by unfold pt; gcongr))

lemma width_zero (N : ℕ) : width 0 N = log (pt N) := by simp [width,pt]

lemma width_mono (K : ℕ) (h : N ≤ N') : width K N ≤ width K N' :=
  sub_le_sub_right (log_le_log (pt_pos N) (by unfold pt; gcongr)) _

lemma band_pos {t : ℝ} (ht : t ∈ Set.uIcc (cut N) (cut K)) : 0 < t :=
  lt_of_lt_of_le (lt_min (cut_pos _) (cut_pos _)) ht.1

lemma cut_anti (h : K ≤ N) : cut N ≤ cut K :=
  one_div_le_one_div_of_le (pt_pos K) (by unfold pt; gcongr)

lemma width_int (N K : ℕ) :
    IntervalIntegrable (fun t => t⁻¹) volume (cut N) (cut K) :=
  (continuousOn_id.inv₀ (fun _ ht => (band_pos ht).ne')).intervalIntegrable

lemma width_integral (N K : ℕ) : (∫ t in cut N..cut K, t⁻¹) = width K N := by
  have h := intervalIntegral.integral_add_adjacent_intervals (width_int N K) (log_int K)
  rw [log_integral,log_integral] at h
  exact eq_sub_of_add_eq h

def invAt (K s : ℕ) := if K ≤ s then 1 / den s else 0

lemma invAt_le (h : K ≤ N) : ∑ s ∈ range N, invAt K s ≤ width K N := by
  induction N, h using Nat.le_induction with
  | base =>
    rw [show (∑ s ∈ range K, invAt K s) = 0 from sum_eq_zero
      fun _ hs => ite_eq_right (not_le.mpr (mem_range.mp hs))]
    exact width_nn le_rfl
  | succ N h ih =>
    rw [sum_range_succ,invAt,ite_eq_left h]
    unfold width at *
    linarith only [ih,(log_bounds N).1]

lemma Above.pair (hf : Above F K) {p : Pair} (hp : p ∈ pairs F) : K ≤ total p :=
  le_trans (hf _ (mem_product.mp hp).1) (Nat.le_add_right _ _)

lemma Above.zero (hf : Above F K) {s : ℕ} (hs : s < K) : reps F s = 0 := by
  have h : (pairs F).filter (fun p => total p = s) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    exact hs.not_ge (he ▸ hf.pair hp)
  simp [reps,countAt,h]

lemma Above.mass_zero (hf : Above F K) {s : ℕ} (hs : s < K) (H : ℕ) (w : Shift → ℝ) :
    mass (pairs F ×ˢ range H) shifted w s = 0 := by
  refine sum_eq_zero fun p hp => ?_
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  have hh : K ≤ total p.1 := hf.pair (mem_product.mp hp).1
  unfold shifted at he
  omega

end Erdos749.Angular
