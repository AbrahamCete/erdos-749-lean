import Erdos749.TwinBaseStock
import Erdos749.CascadeAssemble

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade.TwinBase

/-! A two-clock specialization with a spherical bottom. -/

structure PairPlan where
  a : Clock
  b : Clock
  g : ℕ
  w : Price

namespace PairPlan
variable (f : PairPlan)

def lev : Level := ⟨f.a, f.b.h, f.b.e⟩
def D := f.lev.H
def L := f.a.start + f.b.start + (4*f.b.h+16) + f.g + deadline (ambient f.D) f.D
def frame (N : ℕ) : State := ⟨f.L,N,f.g,f.w⟩

structure Valid : Prop where
  many : 5 ≤ f.b.e
  wide : 6 ≤ f.a.e
  field : 2*f.b.h+1 ≤ f.D
  mult : 2 ≤ f.g
  cold : ∀ k l, 1 ≤ l → l < k → ¬f.a.Active k l → f.w k l = 0
  one : ∀ k l, 1 ≤ l → l < k → f.a.Active k l → f.b.Active k l → f.b.BottomRate f.D k l
  two : ∀ k l, 1 ≤ l → l < k → ¬f.a.Active k l → f.b.Active k l → TwoRate f.b f.D k l
  balance : ∀ k l, 1 ≤ l → l < k → f.a.Active k l →
    f.lev.R*l+16*k ≤ f.w k l * f.g
  pay : ∀ k l, 1 ≤ l → l < k → f.a.Active k l →
    f.w k l + (f.lev.excess f.D k l + 3*k) + f.b.e * exposure k l ≤ f.b.h * exposure k l

variable {f}

lemma Valid.run (h : f.Valid) (N : ℕ) :
    ∃ (R : Row (ambient f.D)) (X : Book),
      Stock (f.frame N) R X f.lev.R f.D 7 24 4 := by
  let s := f.frame N
  have hh : f.a.start ≤ s.L ∧ f.b.start ≤ s.L ∧ 4*f.b.h+16 ≤ s.L ∧
      f.g ≤ s.L ∧ deadline (ambient f.D) f.D ≤ s.L := by
    change f.a.start ≤ f.L ∧ f.b.start ≤ f.L ∧ 4*f.b.h+16 ≤ f.L ∧
      f.g ≤ f.L ∧ deadline (ambient f.D) f.D ≤ f.L
    unfold L; omega
  obtain ⟨ha,hb,hc,hg,hd⟩ := hh
  have hL : 1 ≤ s.L := by omega
  have hp := (ambient_bounds f.D).2.1
  have hp' : 2*f.lev.A < ambient f.D := by
    apply lt_of_le_of_lt _ hp
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_right (by decide)
    unfold D Level.H
    omega
  obtain ⟨R,X,hu,hX⟩ := ensure f.lev f.b (s := s) (by omega : 2^f.D ≤ ambient f.D)
    le_rfl h.field h.many hb hc h.mult hd
    (fun _ _ hkl => h.cold _ _ (hL.trans hkl.1) hkl.2.1)
    (fun _ _ hkl => h.one _ _ (hL.trans hkl.1) hkl.2.1)
    (fun _ _ hkl => h.two _ _ (hL.trans hkl.1) hkl.2.1)
  have he : 4 ≤ f.lev.r := le_trans (by decide : 4 ≤ 5) h.many
  obtain ⟨Y,hY⟩ := f.lev.step (D := f.D) hX hp' ha hg (by decide) he h.wide
    (fun _ _ hkl => h.balance _ _ (hL.trans hkl.1) hkl.2.1)
    (fun k l hkl hk => by
      simpa only [Level.Pay,zero_mul,add_zero,frame,s,lev] using
        h.pay k l (hL.trans hkl.1) hkl.2.1 hk) hu
  exact ⟨R,Y,hY⟩

theorem Valid.growth (h : f.Valid) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2*f.g) ∧
      ∀ α : ℝ, α*((f.D+4:ℕ):ℝ) < ((f.lev.R-7:ℕ):ℝ) →
        ∀ᶠ N : ℕ in atTop, (N:ℝ)^α ≤ ((Erdos749.box A N).card : ℝ) := by
  apply geometric_growth (L := f.L) (by omega)
  · change 1 ≤ f.a.e+f.b.e-7
    have := h.wide
    have := h.many
    omega
  intro N
  obtain ⟨R,X,hX⟩ := h.run N
  refine ⟨seq (f.frame N) R X, cap hX (by change 4 ≤ 2*f.g; have := h.mult; omega),?_⟩
  intro k hk hk'
  simpa only [radixFor,← pow_mul] using prefix_size hX (k := k) ⟨hk,hk'⟩

end PairPlan

end Erdos749.Cascade.TwinBase
