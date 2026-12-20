import Erdos749.GlideLoad

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Glide

/-! The physical load never drops. The virtual prime lengths need not be
monotone: disjoint slices are reserved for all physical times in each bin. -/

structure Plan where
  e : ℕ
  big : 16384 ≤ e

namespace Plan

variable (a : Plan) {k l : ℕ}

def D := 2*a.e+2
abbrev clock := Relay.makeClock a.e a.big
def J := 32*(a.clock.start + a.e + 1)

lemma e_pos : 0 < (a.e:ℝ) := by exact_mod_cast (by have := a.big; omega : 0 < a.e)
lemma large (hk : a.J ≤ k) : a.e ≤ k ∧ 4*(a.e+1)+32 ≤ k ∧ 32*a.clock.start ≤ k := by
  unfold J at hk
  have := a.big
  omega

def target (i : Bool) (k : ℕ) : ℝ :=
  (2*a.e*mass i k - 16*k - 2*a.e) / a.e

def v (i : Bool) (k : ℕ) : ℕ := ⌊a.target i k⌋₊

lemma target_high (i : Bool) (hk : a.J ≤ k) :
    (k:ℝ) / 16 + 1 ≤ a.target i k := by
  rw [target, le_div_iff₀ a.e_pos]
  have hb : (16384:ℝ) ≤ a.e := by exact_mod_cast a.big
  have he : (a.e:ℝ) ≤ k := by exact_mod_cast (a.large hk).1
  linarith [mul_nonneg (sub_nonneg.mpr hb) (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_left (lower i k) a.e_pos.le]

lemma ready (i : Bool) (hk : a.J ≤ k) :
    a.clock.start ≤ a.v i k ∧ k < 2 ^ a.v i k := by
  have h : (k : ℝ) ≤ 16 * a.v i k := by
    unfold v
    linarith [a.target_high i hk, Nat.lt_floor_add_one (a.target i k)]
  have g : k ≤ 16 * a.v i k := by exact_mod_cast h
  have hs : a.clock.start ≤ a.v i k := by have := (a.large hk).2.2; omega
  refine ⟨hs, lt_of_lt_of_le ?_ (a.clock.s.polynomial hs)⟩
  have b : 16384 * a.v i k ≤ a.clock.s.e * a.v i k := Nat.mul_le_mul_right _ a.big
  nlinarith

lemma hi (i : Bool) (hk : a.J ≤ k) :
    (a.e:ℝ)*a.v i k + 16*k + 2*a.e ≤ 2*a.e*mass i k := by
  have h : 0 ≤ a.target i k := by linarith [a.target_high i hk, Nat.cast_nonneg (α := ℝ) k]
  have b := Nat.floor_le h
  change (a.v i k:ℝ) ≤ _ at b
  conv_rhs at b => unfold target
  rw [le_div_iff₀ a.e_pos] at b
  linarith

lemma lo (i : Bool) (hk : a.J ≤ k) :
    2*(a.e:ℝ)*mass i k ≤ (a.e:ℝ)*a.v i k + 19*k := by
  have b := Nat.lt_floor_add_one (a.target i k)
  change _ < (a.v i k:ℝ) + 1 at b
  conv_lhs at b => unfold target
  rw [div_lt_iff₀ a.e_pos] at b
  linarith [show (a.e:ℝ) ≤ k by exact_mod_cast (a.large hk).1]

lemma fits (i : Bool) (hk : a.J ≤ k) : a.v i k ≤ load i k := by
  have h : (a.v i k : ℝ) ≤ load i k := by
    apply le_of_mul_le_mul_left _ a.e_pos
    linarith [a.hi i hk, mul_le_mul_of_nonneg_left (room i k) a.e_pos.le,
      mul_le_mul_of_nonneg_left (approx i k).1 a.e_pos.le, a.e_pos, Nat.cast_nonneg (α := ℝ) k]
  exact_mod_cast h

lemma total (hk : a.J ≤ k) : a.v true k + a.v false k ≤ k :=
  (Nat.add_le_add (a.fits true hk) (a.fits false hk)).trans (load_sum k).le

lemma few (i : Bool) (hk : a.J ≤ k) : a.v i k ≤ k := (a.fits i hk).trans (load_le i k)

def net := ⌊2*(a.e:ℝ)*c⌋₊ - 64

lemma net_bounds : 1 ≤ a.net ∧ a.net ≤ a.e := by
  have h₁ := Nat.floor_le (show 0 ≤ 2*(a.e:ℝ)*c by have := c_pos; positivity)
  have h₂ := Nat.lt_floor_add_one (2*(a.e:ℝ)*c)
  have h₃ : (16384:ℝ) ≤ a.e := by exact_mod_cast a.big
  have hl : (65:ℝ) ≤ ⌊2*(a.e:ℝ)*c⌋₊ := by unfold c at *; linarith
  have hh : (↑⌊2*(a.e:ℝ)*c⌋₊:ℝ) ≤ a.e := by unfold c at *; linarith
  have hl' : 65 ≤ ⌊2*(a.e:ℝ)*c⌋₊ := by exact_mod_cast hl
  have hh' : ⌊2*(a.e:ℝ)*c⌋₊ ≤ a.e := by exact_mod_cast hh
  unfold net
  omega

lemma profit (hk : a.J ≤ k) :
    a.net*k + 64*k ≤ a.e*a.v true k + a.e*a.v false k + 38*k := by
  have hb := a.net_bounds.1
  have hf : (a.net:ℝ) + 64 ≤ 2*a.e*c := by
    have hh : a.net + 64 = ⌊2*(a.e:ℝ)*c⌋₊ := by unfold net at *; omega
    exact (show (a.net:ℝ) + 64 = _ by exact_mod_cast hh).le.trans
      (Nat.floor_le (by have := c_pos; positivity))
  have h : (a.net:ℝ)*k+64*k ≤ (a.e:ℝ)*a.v true k + a.e*a.v false k + 38*k := by
    linarith [mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg (α := ℝ) k), a.lo true hk,
      a.lo false hk, congrArg (fun x : ℝ => 2*a.e*x) (mass_sum k)]
  exact_mod_cast h

end Plan

end Erdos749.Glide
