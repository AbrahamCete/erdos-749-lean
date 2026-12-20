import Erdos749.PoissonLaw

/-!
Sharp support thresholds through fifth order for the relaxation that
tests a *single* count of distinct unordered pairs by Poisson factorial
moments. The inequalities include a quantitative quartic separator.
-/

open Finset
noncomputable section
namespace Erdos749.Moment

def feasible (d g : ℕ) := ∃ u w, Law d g u w

theorem Law.enlarge {d g h : ℕ} {u : ℝ} {w : ℕ → ℝ} (p : Law d g u w)
    (hg : g ≤ h) : feasible d h := by
  refine ⟨u,fun n => if n < g then w n else 0, ?_, ?_⟩
  · intro n _
    split
    · exact p.pos _ (mem_range.mpr ‹_›)
    · exact le_rfl
  · intro j hj
    rw [← p.moment j hj]
    calc
      _ = ∑ n ∈ range g, (if n < g then w n else 0) * fall j (n+1) := by
        symm
        exact sum_subset (range_mono hg) fun n _ hn => by
          simp [show ¬ n < g by simpa using hn]
      _ = _ := sum_congr rfl fun n hn => by simp [mem_range.mp hn]

theorem four_three : Law 3 4 2 (fun n => [2/3,0,0,1/3].getD n 0) := by
  constructor
  · intro n hn
    rw [mem_range] at hn
    interval_cases n <;> norm_num [List.getD]
  · intro j hj
    interval_cases j <;> norm_num [sum_range_succ, fall, Nat.descFactorial, List.getD]

theorem eight_five : Law 5 8 (10/3)
    (fun n => ([3670,2114,0,7420,1064,0,196,845].getD n 0) / 15309) := by
  constructor
  · intro n hn
    rw [mem_range] at hn
    interval_cases n <;> norm_num [List.getD]
  · intro j hj
    interval_cases j <;> norm_num [sum_range_succ, fall, Nat.descFactorial, List.getD]

/-- At g = 4 the Poisson law through second order is uniquely determined.
In particular its fourth factorial moment is 8, not 2^4. -/
theorem rigid {u : ℝ} {w : ℕ → ℝ} (p : Law 2 4 u w) :
    u = 2 ∧ w 0 = 2/3 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 1/3 ∧
    ∑ n ∈ range 4, w n * fall 4 (n+1) = 8 := by
  have hm := p.mass
  have h₁ := p.moment 1 (by decide)
  have h₂ := p.moment 2 (by decide)
  have hw := p.pos 1 (by decide)
  have hv := p.pos 2 (by decide)
  norm_num [sum_range_succ, fall, Nat.descFactorial] at hm h₁ h₂ ⊢
  have he : (u-2)^2 = 0 := by linarith [sq_nonneg (u-2)]
  have hu : u = 2 := by nlinarith
  rw [hu] at h₁ h₂ ⊢
  norm_num at h₁ h₂
  refine ⟨rfl,?_⟩
  constructor
  · linarith
  · exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma quartic_sign (k : ℕ) (hk : k ≤ 7) :
    84 - 84 * fall 1 k + 37 * fall 2 k - 9 * fall 3 k + fall 4 k ≤
      if k = 0 then 84 else 0 := by
  interval_cases k <;> norm_num [fall, Nat.descFactorial]

lemma quartic_min (x : ℝ) :
    8/3 ≤ 84 - 84*x + 37*x^2 - 9*x^3 + x^4 := by
  linarith only [sq_nonneg ((x-3)*(2*(x-3)+3)), sq_nonneg (31*(x-3)+6)]

theorem no_seven {d g : ℕ} (hd : 4 ≤ d) (hg : g ≤ 7) : ¬ feasible d g := by
  rintro ⟨x,w,p⟩
  have he := sum_le_sum (s := range g) fun n hn => mul_le_mul_of_nonneg_left
    (quartic_sign (n+1) (le_trans (mem_range.mp hn) hg)) (p.pos n hn)
  simp only [Nat.succ_ne_zero, ite_false, mul_zero, sum_const_zero, mul_add, mul_sub,
    mul_left_comm (w _) 84, mul_left_comm (w _) 37, mul_left_comm (w _) 9,
    sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, p.mass,
    p.moment 1 (by omega), p.moment 2 (by omega), p.moment 3 (by omega),
    p.moment 4 hd, pow_one] at he
  linarith [quartic_min x]

theorem low_threshold {d g : ℕ} (hd : 2 ≤ d) (he : d ≤ 3) :
    feasible d g ↔ 4 ≤ g := by
  refine ⟨?_,fun h => (four_three.weaken he).enlarge h⟩
  rintro ⟨x,w,p⟩
  by_contra hn
  obtain ⟨z,v,hv⟩ := (p.weaken hd).enlarge (by omega : g ≤ 3)
  have h₀ := hv.mass
  have h₁ := hv.moment 1 (by decide)
  have h₂ := hv.moment 2 (by decide)
  have h := hv.pos 1 (by decide)
  norm_num [sum_range_succ, fall, Nat.descFactorial] at h₀ h₁ h₂
  linarith [sq_nonneg (2*z-3)]

theorem high_threshold {d g : ℕ} (hd : 4 ≤ d) (he : d ≤ 5) :
    feasible d g ↔ 8 ≤ g := by
  refine ⟨fun h => ?_,fun h => (eight_five.weaken he).enlarge h⟩
  by_contra hn
  exact no_seven hd (by omega) h

end Erdos749.Moment
