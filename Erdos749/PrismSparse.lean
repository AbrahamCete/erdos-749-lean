import Erdos749.ExposureParameters

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Prism

open Exposure

/-! On targets where the diagonal may occur, a sufficiently
small prescribed mean allows one fewer strict hit. The probability
of a miss is left free on these targets. -/

variable {k g : ℕ}

lemma decreasing (k : ℕ) (f : ℕ → ℝ)
    (hp : ∀ j ≤ k, 0 ≤ f j) (hd : ∀ j < k, f (j+1) ≤ f j) :
    ∃ w : ℕ → ℝ, (∀ i ≤ k, 0 ≤ w i) ∧
      ∀ j ≤ k, ∑ i ∈ range (k+1), w i * fall j i = f j := by
  induction k generalizing f with
  | zero =>
    exact ⟨f,hp,fun j hj => by simp [Nat.eq_zero_of_le_zero hj,fall]⟩
  | succ k ih =>
    obtain ⟨w,hw,hm⟩ := ih (fun i => f (i+1))
      (fun j hj => hp _ (by omega)) (fun j hj => hd _ (by omega))
    let u (i : ℕ) := w i/((i:ℝ)+1)
    have hu : ∑ i ∈ range (k+1), u i ≤ f 0 := by
      refine le_trans ?_ (hd 0 (by omega))
      have he := hm 0 (by omega)
      simp [fall] at he
      rw [← he]
      exact sum_le_sum fun i hi => div_le_self (hw _ (by rw [mem_range] at hi; omega))
        (by simp)
    let v : ℕ → ℝ
      | 0 => f 0 - ∑ i ∈ range (k+1), u i
      | i+1 => u i
    refine ⟨v,?_,?_⟩
    · rintro (_|i) hi
      · exact sub_nonneg.mpr hu
      exact div_nonneg (hw i (by omega)) (by positivity)
    rintro (_|j) hj
    · rw [sum_range_succ']
      simp [v,fall]
    rw [sum_range_succ',show fall (j+1) 0 = 0 by simp [fall,Nat.descFactorial],
      mul_zero,add_zero,← hm j (by omega)]
    exact sum_congr rfl fun i _ => by
      rw [fall_step]
      change w i / ((i:ℝ)+1) * _ = _
      field_simp

lemma scarce (hk : k ≤ g) : Nonempty (Params k g (1/2) 1) := by
  let B (f : ℕ → ℝ) :=
    (∀ i ∈ range (k+1), 0 < f i) ∧ (∀ i ∈ range k, f (i+1) < f i)
  have ht (i) : Tendsto (fun x => Exposure.model x i) (𝓝 (point (1/2))) (𝓝 ((1/2:ℝ)^i)) := by
    have := (model_cont (by norm_num : (0:ℝ) < 1/2) i).tendsto
    rw [model_point (by norm_num)] at this
    exact this
  have hh : ∀ᶠ x in 𝓝 (point (1/2)), B (Exposure.model x) := by
    apply Eventually.and
    · exact (eventually_all_finite (range (k+1)).finite_toSet).mpr
        fun i _ => (ht i).eventually_const_lt (by positivity)
    exact (eventually_all_finite (range k).finite_toSet).mpr
      fun i _ => (ht (i+1)).eventually_lt (ht i) (by
        rw [pow_succ]
        linarith [show (0:ℝ) < (1/2)^i by positivity])
  apply flexible_parameters (by norm_num)
  refine local_models (g := g)
    (fun m l r => ∃ z ≤ (1:ℝ), ∃ q, Counts k g m l r z q) (by norm_num) B hh ?_
  intro m l r hl hr hm he
  obtain ⟨w,hw,hw'⟩ := decreasing k (hyper m l r)
    (fun i hi => (he.1 _ (mem_range.mpr (by omega))).le)
    (fun i hi => (he.2 _ (mem_range.mpr hi)).le)
  have hz : w 0 ≤ 1 := by
    have hw₀ := hw' 0 (Nat.zero_le _)
    rw [sum_range_succ'] at hw₀
    simp [fall,hyper] at hw₀
    have hp : 0 ≤ ∑ i ∈ range k, w (i+1) :=
      sum_nonneg fun i hi => hw _ (Nat.succ_le_of_lt (mem_range.mp hi))
    linarith
  refine ⟨w 0,hz,fun i => if i < k then w (i+1) else 0,
    hw 0 (Nat.zero_le _),hl,hr,hm,fun i _ => ?_,?_⟩
  · split_ifs with h
    · exact hw _ (by omega)
    exact le_rfl
  intro j hj
  rw [← hw' j hj,sum_range_succ']
  congr 1
  simp only [ite_mul,zero_mul,← sum_filter,← mem_range, filter_mem_eq_inter,
    inter_eq_right.mpr (range_mono hk)]

end Erdos749.Moment.Prism
