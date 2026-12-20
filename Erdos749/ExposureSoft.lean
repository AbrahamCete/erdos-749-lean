import Erdos749.ExposureNecessary

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Exposure

/-! The d = 6,7 threshold changes when an arbitrarily small *positive*
fraction of misses is allowed. At fixed zero mass z, the other four
cardinality weights are uniquely determined by the first three moments. -/

variable {u t z : ℝ} {m l r : ℕ}

def curve (z : ℝ) (f : ℕ → ℝ) (i : ℕ) :=
  if i = 0 then (24*(1-z) - 18*f 1 + 6*f 2 - f 3)/6
  else if i = 1 then (f 3 - 5*f 2 + 12*f 1 - 12*(1-z))/2
  else if i = 2 then (-f 3 + 4*f 2 - 8*f 1 + 8*(1-z))/2
  else (f 3 - 3*f 2 + 6*f 1 - 6*(1-z))/6

lemma curve_counts (hz : 0 ≤ z) (hl : 4 ≤ l) (hr : 4 ≤ r) (hm : l+r ≤ m)
    (hp : ∀ i < 4, 0 < curve z (hyper m l r) i) :
    ∃ q, Counts 3 4 m l r z q := by
  refine ⟨_,hz,hl,hr,hm,fun i hi => (hp i hi).le,?_⟩
  have he : hyper m l r 0 = 1 := by simp [hyper,fall]
  intro j hj
  interval_cases j <;> norm_num [Finset.sum_range_succ,curve,he,fall,Nat.descFactorial] <;> ring

lemma curve_cont (hu : 0 < u) (z : ℝ) (i) :
    ContinuousAt (fun x => curve z (model x) i) (point u) := by
  have h₁ := model_cont hu 1
  have h₂ := model_cont hu 2
  have h₃ := model_cont hu 3
  unfold curve
  split_ifs <;> fun_prop

lemma curve_pos (ht : 0 < t) (ha : t < 1/10) :
    ∀ i < 4, 0 < curve (2*t/5) (model (point (2-t))) i := by
  have hu : 0 < 2-t := by linarith
  have h₂ : t^2 ≤ t := by nlinarith
  have h₃ : t^3 ≤ t^2 := by nlinarith
  have h₄ : t^2 ≤ t/10 := by nlinarith
  have h₅ : 0 ≤ t^3 := by positivity
  intro i hi
  interval_cases i <;> norm_num [curve,model_point hu] <;> linarith

lemma soft_stable (ht : 0 < t) (ha : t < 1/10) :
    ∃ a : ℝ, 0 < a ∧ Stable 3 4 (2-t) a (2*t/5) := by
  have hu : 0 < 2-t := by linarith
  refine locally_stable hu (fun f => ∀ i < 4, 0 < curve (2*t/5) f i) ?_
    (fun _ _ _ => curve_counts (by positivity))
  simp_rw [← Finset.mem_range]
  apply (eventually_all_finset (range 4)).mpr
  exact fun i hi => (curve_cont hu _ i).tendsto.eventually_const_lt
    (curve_pos ht ha _ (mem_range.mp hi))

/-- The expected miss probability can be made smaller than any prescribed
tolerance on all late targets. The distributions need not be consistent. -/
theorem soft_nine {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Coin, Tendsto a.p atTop (𝓝 0) ∧ Soft ε a 7 9 := by
  let t := min ε (1/20)
  have ht : 0 < t := by unfold t; positivity
  have ha : t < 1/10 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨a,hs,h⟩ := soft_lift (by linarith : 0 < 2-t) (soft_stable ht ha)
  refine ⟨a,hs,?_⟩
  filter_upwards [h] with n hn
  intro N hN
  obtain ⟨v,hv,he,hm⟩ := hn N hN
  exact ⟨v,hv,he.trans (by linarith only [ht,show t ≤ ε from min_le_left _ _]),hm⟩

end Erdos749.Moment.Exposure
