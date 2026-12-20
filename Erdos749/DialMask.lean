import Erdos749.DialBudget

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

def Shaded (M R : ℕ) (f : Dye p T) (c : Fin T) (x : ZMod p) :=
  ∃ a : ZMod p, Labeled M R f c a ∧ Short (3*R) (x-a)

def Painted (M R : ℕ) (f : Dye p T) :=
  ∀ c : Fin T, ∀ x y : ZMod p, ∃ α ∈ ratios M,
    Shaded M R f c (peg p M R c + ray x α) ∧ Shaded M R f c (peg p M R c + ray y α.swap)

namespace Layout
variable (h : Layout p M R T)
include h

lemma shaded {f : Dye p T} (ha : α ∈ ratios M) (he : bucket M R x = bucket M R y)
    (hl : Labeled M R f c₁ (h.spoke c₁ y α)) :
    Shaded M R f c₁ (peg p M R c₁ + ray x α) := by
  refine ⟨_,hl,?_⟩
  have hh := (h.net_close ha he).add (h.spoke_dist c₁ y α)
  rw [show R+2*R=3*R by omega,
    show ray x α - ray y α + (peg p M R c₁ + ray y α - h.spoke c₁ y α) =
      peg p M R c₁ + ray x α - h.spoke c₁ y α by ring] at hh
  exact hh

theorem mask : ∃ f : Dye p T, Painted M R f := by
  obtain ⟨f,hf⟩ := h.draw
  refine ⟨f,fun c x y => ?_⟩
  obtain ⟨u,hu,hu'⟩ := h.net_covers x
  obtain ⟨v,hv,hv'⟩ := h.net_covers y
  obtain ⟨α,ha,hh⟩ := hf c u hu v hv
  obtain ⟨hx,hy⟩ := h.lit ha hh
  have hr := (h.open_mem ha).1
  exact ⟨_,hr,h.shaded hr hu' hx,h.shaded (swap_mem hr) hv' hy⟩

lemma slope_color {f : Dye p T} {a b x y z w : ZMod p}
    (ha : Labeled M R f c₁ a) (hb : Labeled M R f c₂ b)
    (hx : Short (6*R) (x-a)) (hy : Short (6*R) (y-a))
    (hz : Short (6*R) (z-b)) (hw : Short (6*R) (w-b))
    (he : x+y=z+w) : c₁ = c₂ := by
  apply h.distinguish ha hb
  have hu := (hz.add hw).sub (hx.add hy)
  rw [show z-b+(w-b)-(x-a+(y-a))=2*(a-b) by linear_combination -he] at hu
  exact hu.mono (by omega)

end Layout

end Erdos749.Dial
