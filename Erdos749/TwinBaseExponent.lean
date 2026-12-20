import Erdos749.TwinBaseRun

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade.TwinBase

/-! An explicit rate near the limiting solution
`1 - 2c - (2c/3) (7c-3)/(3(1-c)) - c²/18 = 0`. -/

def primary : Clock := ⟨20287555428880,9348315400040,by decide,by decide⟩
def secondary : Clock := ⟨9712444571118,4674157700020,by decide,by decide⟩

def plan : PairPlan where
  a := primary
  b := secondary
  g := 3
  w := fun k l => if primary.Active k l then secondary.e*l + 100*k else 0

lemma valid : plan.Valid := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,?_,?_,?_⟩
  · intro k l _ _ ha
    simp only [plan] at ha ⊢
    rw [ite_eq_right ha]
  · intro k l hl hkl ha _
    simp only [Clock.BottomRate,PairPlan.D,PairPlan.lev,Level.H,plan,primary,secondary,
      Clock.Active] at ha ⊢
    omega
  · intro k l hl hkl _ hb
    simp only [TwoRate,PairPlan.D,PairPlan.lev,Level.H,plan,primary,secondary,Clock.Active] at hb ⊢
    omega
  · intro k l _ _ ha
    simp only [plan,PairPlan.lev,Level.R] at ha ⊢
    rw [ite_eq_left ha]
    simp only [primary,secondary]
    omega
  · intro k l hl hkl ha
    simp only [plan] at ha ⊢
    rw [ite_eq_left ha]
    simp only [PairPlan.D,PairPlan.lev,Level.H,Level.excess,primary,secondary,Clock.Active,
      exposure] at ha ⊢
    split <;> omega

/-- An infinite set at ordered cap six, with one simultaneous lower
bound at every sufficiently large prefix. -/
theorem cap_six :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 6) ∧
      ∀ᶠ N : ℕ in atTop, (N:ℝ)^(0.46741577:ℝ) ≤ ((Erdos749.box A N).card : ℝ) := by
  obtain ⟨A,hA,hc,h⟩ := valid.growth
  refine ⟨A,hA,hc,h _ ?_⟩
  norm_num [PairPlan.D,PairPlan.lev,Level.R,Level.H,plan,primary,secondary]

end Erdos749.Cascade.TwinBase
