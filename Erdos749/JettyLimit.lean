import Erdos749.JettyJourney

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Jetty
open Trellis Harbor Splice Timber


open scoped Pointwise

/-- A single set with full lower density of the sumset, any prescribed
divergent overhead on square-root growth, and a pointwise representation
bound of order log x (log log log x)^2 / (log log x)^2. -/
theorem full {G : ℕ → ℕ} (h : Tendsto G atTop atTop) :
    ∃ A : Set ℕ, 1 ≤ (A+A).lowerDensity ∧ Pace A refined ∧
      ∀ x : ℕ, 0 < x → preCount A x ≤ G x*√(x : ℝ) := by
  obtain ⟨Q,C,b,B,hb,hs⟩ := Splice.supply
  have hh : Tendsto (fun n => G n/2) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [h.eventually (eventually_ge_atTop (2*a))] with i hi
    omega
  obtain ⟨j,hj,hj',hu⟩ := allowance hh
  let k := fun n => min (j n) (purse n)
  have hk : Monotone k := hj.min purse_mono
  have ht : Tendsto k atTop atTop := two_high hj' purse_high
  have ha : ∀ᶠ n in atTop, 0 < k n ∧ k n ≤ purse n := by
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    exact ⟨hn,min_le_right ..⟩
  obtain ⟨S,hS,hl,hp⟩ := journey hs hb ha
  refine ⟨pile S,full_density ?_,hp,?_⟩
  · intro ε hε
    filter_upwards [hl,ht.eventually (local_small Q (8*C) hε)] with n hn he
    exact hn.trans (mul_le_mul_of_nonneg_right he (by positivity))
  · intro x hx
    apply variable_thin (k:=fun i => 2*k i) (fun _ _ h => Nat.mul_le_mul_left 2 (hk h)) _ _ hx
    · intro i
      have hh := hu i
      unfold k
      omega
    · intro i
      rw [← mul_assoc 2 2]
      exact hS i

/-- For any fixed loss there is a thin set with the same refined pointwise bound. -/
theorem fixed {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : Set ℕ) (D : ℝ), 0 < D ∧ 1-ε ≤ (A+A).lowerDensity ∧ Pace A refined ∧
      ∀ x : ℕ, 0 < x → preCount A x ≤ D*√(x : ℝ) := by
  obtain ⟨Q,C,b,B,hb,hs⟩ := Splice.supply
  obtain ⟨j,hj,he⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (local_small Q (8*C) (show 0 < ε/17 by positivity))).exists
  obtain ⟨S,hS,hl,hp⟩ := journey (A:=fun _ => j) hs hb
    ((purse_high.eventually (eventually_ge_atTop j)).mono fun _ hn => ⟨hj,hn⟩)
  refine ⟨pile S,34*(4*j),by positivity,?_,hp,fun _ hx => thin (by positivity) ?_ hx⟩
  · rw [show 1-ε = 1-17*(ε/17) by ring]
    exact density (by positivity) (hl.mono (fun n hn =>
      hn.trans (mul_le_mul_of_nonneg_right he (by positivity))))
  · intro i
    exact_mod_cast hS i

end Erdos749.Jetty
