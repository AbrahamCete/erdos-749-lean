import Erdos749.GlideWidth

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Glide

namespace Plan
variable (a : Plan) {i : Bool} {k l : ℕ}

def bits (i : Bool) (k : ℕ) := a.e * a.v i k

def Live (i : Bool) (k l : ℕ) := a.D * load i l ≤ a.bits i k + a.bits i l + 1

def cost (i : Bool) (k l : ℕ) := a.bits i k + a.bits i l + 4 - a.D * load i l

lemma hot (hl : a.J ≤ l) (ht : l ≤ k) (h : a.Live i k l) :
    depth i l < mass i l + mass i k := by
  apply lt_of_mul_lt_mul_left _ (mul_nonneg (by norm_num) a.e_pos.le : 0 ≤ 2*(a.e:ℝ))
  unfold Live bits D at h
  have d : ((2:ℝ)*a.e+2)*load i l ≤ (a.e:ℝ)*a.v i k + a.e*a.v i l + 1 := by exact_mod_cast h
  linarith [a.hi i (hl.trans ht), a.hi i hl,
    mul_le_mul_of_nonneg_left (approx i l).1 a.e_pos.le,
    Nat.cast_nonneg (α := ℝ) (load i l), Nat.cast_nonneg (α := ℝ) k,
    Nat.cast_nonneg (α := ℝ) l, show (16384:ℝ) ≤ a.e by exact_mod_cast a.big]

lemma quiet (i : Bool) (hk : a.J ≤ k) : ¬ a.Live i k k := by
  intro h
  linarith [a.hot hk le_rfl h, room i k]

lemma tab (hl : a.J ≤ l) (ht : l ≤ k) (h : a.Live i k l) :
    (a.bits i l:ℝ) + 2*a.cost i k l + 32*k ≤
      2*a.e*(2*mass i k + 3*mass i l - 2*depth i l) := by
  unfold cost
  rw [Nat.cast_sub (by unfold Live at h; omega)]
  unfold bits D
  push_cast
  linarith [a.hi i (hl.trans ht), a.hi i hl,
    mul_le_mul_of_nonneg_left (approx i l).1 a.e_pos.le,
    Nat.cast_nonneg (α := ℝ) (load i l), Nat.cast_nonneg (α := ℝ) l,
    show (16384:ℝ) ≤ a.e by exact_mod_cast a.big]

lemma single_cost (hl : a.J ≤ l) (ht : l ≤ k) (h : a.Live i k l) :
    a.bits i l + 2*a.cost i k l + 32*k ≤ 2*(a.D*(k-l)) := by
  have z := single i ht (a.hot hl ht h)
  have f : (a.bits i l:ℝ) + 2*a.cost i k l + 32*k ≤ 2*(a.D*((k-l:ℕ):ℝ)) := by
    rw [Nat.cast_sub ht]
    unfold D
    push_cast
    linarith [mul_le_mul_of_nonneg_left z a.e_pos.le, a.tab hl ht h,
      show (l:ℝ) ≤ k by exact_mod_cast ht]
  exact_mod_cast f

lemma joint_cost (hl : a.J ≤ l) (ht : l ≤ k) (h : ∀ i, a.Live i k l) :
    a.bits true l + a.bits false l + 2*(a.cost true k l + a.cost false k l) + 32*k ≤
      2*(a.D*(k-l)) := by
  have z := joint ht fun i => a.hot hl ht (h i)
  have f : (a.bits true l:ℝ) + a.bits false l +
      2*((a.cost true k l:ℝ) + a.cost false k l) + 32*k ≤ 2*(a.D*((k-l:ℕ):ℝ)) := by
    rw [Nat.cast_sub ht]
    unfold D
    push_cast
    linarith [mul_le_mul_of_nonneg_left z a.e_pos.le,
      a.tab hl ht (h true), a.tab hl ht (h false),
      congrArg (fun x : ℝ => a.e*x) (mass_sum k), congrArg (fun x : ℝ => a.e*x) (mass_sum l),
      congrArg (fun x : ℝ => a.e*x) (depth_sum l),
      show (l:ℝ) ≤ k by exact_mod_cast ht, Nat.cast_nonneg (α := ℝ) k]
  exact_mod_cast f

end Plan

end Erdos749.Glide
