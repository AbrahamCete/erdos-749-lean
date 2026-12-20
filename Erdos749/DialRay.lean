import Erdos749.DialGrid
import Erdos749.DialPairs

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Dial
open Trellis

open scoped BigOperators
open Function
variable {a b c d e f g i j k l m n p q r s t u v w M T R : ℕ}
variable {x y z : ZMod p}
variable [Fact p.Prime]
variable {α β : Pair} {c₁ c₂ : Fin T}

def slope (p : ℕ) [Fact p.Prime] (α : Pair) : ZMod p := (α.1:ZMod p) / α.2
def ray (x : ZMod p) (α : Pair) := slope p α * x

def peg (p M R : ℕ) (c : Fin T) : ZMod p := ((c.val * (M^20*R) : ℕ) : ZMod p)

namespace Layout
variable (h : Layout p M R T)
include h

lemma clear (hα : α ∈ ratios M) (x : ZMod p) :
    (α.2:ZMod p) * ray x α = α.1 * x := by
  obtain ⟨hl,hu⟩ := (factors hα).2.1
  rw [ray,slope,← mul_assoc,mul_div_cancel₀ _ (h.nonzero hl hu)]

lemma slope_pos (hα : α ∈ ratios M) : slope p α ≠ 0 :=
  div_ne_zero (h.nonzero (factors hα).1.1 (factors hα).1.2)
    (h.nonzero (factors hα).2.1.1 (factors hα).2.1.2)

lemma transfer (hα : α ∈ ratios M) :
    slope p α * slope p α.swap = 1 := by
  rw [show slope p α.swap = (slope p α)⁻¹ by simp [slope],mul_inv_cancel₀ (h.slope_pos hα)]

def sample (h : Layout p M R T) (x : ZMod p) := (grid_cover h x).choose

lemma sample_mem (x : ZMod p) : h.sample x ∈ grid p R := (grid_cover h x).choose_spec.1

lemma sample_dist (x : ZMod p) : Short (2*R) (x-h.sample x) :=
  (grid_cover h x).choose_spec.2

def spoke (h : Layout p M R T) (c : Fin T) (x : ZMod p) (α : Pair) :=
  h.sample (peg p M R c + ray x α)

lemma spoke_mem (c : Fin T) (x : ZMod p) (α : Pair) :
    h.spoke c x α ∈ grid p R := h.sample_mem _

lemma spoke_dist (c : Fin T) (x : ZMod p) (α : Pair) :
    Short (2*R) (peg p M R c + ray x α - h.spoke c x α) := h.sample_dist _

lemma beside (hα : α ∈ ratios M) (hy : y ∈ around R (h.spoke c₁ x α)) :
    Short (28*M*R) ((α.2:ZMod p)*(2*(y - peg p M R c₁)) - (α.1:ZMod p)*(2*x)) := by
  have he := ((mem_around.mp hy).2.neg.sub (h.spoke_dist c₁ x α).twice).scale α.2
  rw [show (α.2:ZMod p) * (-(2*(h.spoke c₁ x α-y)) -
      2*(peg p M R c₁ + ray x α - h.spoke c₁ x α)) =
      (α.2:ZMod p)*(2*(y - peg p M R c₁)) - 2*(α.2*ray x α) by ring,h.clear hα] at he
  rw [show (α.1:ZMod p)*(2*x) = 2*(α.1*x) by ring]
  exact he.mono (by nlinarith [(factors hα).2.1.2])

lemma distinct_base (hc : c₁.val < c₂.val) (hk : 0 < k) (hu : k ≤ M^12) :
    ¬Short (M^15*R) ((k:ZMod p)*(peg p M R c₂ - peg p M R c₁)) := by
  let d := c₂.val - c₁.val
  have hb : 0 < d := Nat.sub_pos_of_lt hc
  have hd : d ≤ M := (Nat.sub_le ..).trans (c₂.isLt.le.trans h.ink)
  have he : (k:ZMod p)*(peg p M R c₂ - peg p M R c₁) =
      ((k*d*(M^20*R) : ℕ) : ZMod p) := by
    unfold peg d
    rw [mul_assoc k _ _,Nat.sub_mul,Nat.cast_mul k,Nat.cast_sub (Nat.mul_le_mul_right _ hc.le)]
  rw [he]
  have hr : k*d*(M^20*R) ≤ M^33*R := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hu hd))).trans_eq
      (by ring)
  have hh : M^15 < M^20 := Nat.pow_lt_pow_right (by have := h.base;omega) (by decide)
  have hp := Nat.mul_lt_mul_of_pos_right hh h.rpos
  have hm := Nat.mul_le_mul_right R (h.expand (le_refl (M^33)) (by decide : 33 < 48))
  have hs := Nat.mul_le_mul_right R (Nat.pow_le_pow_right h.pos (by decide : 20 ≤ 33))
  have hl := Nat.le_mul_of_pos_left (M^20*R) (Nat.mul_pos hk hb)
  intro hq
  have ht := Short.ordinary (a:=k*d*(M^20*R)) (b:=M^15*R)
    (by have := h.fits;rw [mul_assoc 1024] at hm;omega) le_rfl hq
  omega

lemma spaced (hc : c₁ ≠ c₂) (hk : 0 < k) (hu : k ≤ M^12) :
    ¬Short (M^15*R) ((k:ZMod p)*(peg p M R c₁ - peg p M R c₂)) := by
  intro hh
  rcases lt_or_gt_of_ne hc with ht|ht
  · exact h.distinct_base ht hk hu (by rw [← neg_sub, mul_neg]; exact hh.neg)
  exact h.distinct_base ht hk hu hh

end Layout

end Erdos749.Dial
