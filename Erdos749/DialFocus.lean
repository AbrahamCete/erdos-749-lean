import Erdos749.DialScales
import Erdos749.DialMask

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

variable {a b c d ν δ : ZMod p}

lemma focus (hi : a ≠ 0) (hj : b ≠ 0) (hg : δ*b^2 + a^2 ≠ 0)
    (z t : ZMod p) :
    let k := δ*b^2/(δ*b^2 + a^2)
    let l := a^2/(a^2 + δ*b^2)
    let u := z+(a/b)*t
    let v := z+(b/a)*(-δ*t)
    k*u+l*v = z ∧ k*u^2+l*v^2 = z^2+δ*t^2 := by
  dsimp only
  rw [add_comm (a^2) (δ*b^2)]
  constructor <;> field_simp <;> ring

lemma Certain.branch (h : Certain M ν) (hp : 7 < p) (x : ZMod p) :
    ∃ δ ∈ ({1,ν} : Finset (ZMod p)), ∃ t, x=δ*t^2 := by
  rcases Erdos749.Packets.Lift.square_dichotomy hp h.nonsquare x with ⟨t,ht⟩|⟨t,ht⟩
  · exact ⟨1,mem_insert_self ..,t,by rw [one_mul,ht]⟩
  exact ⟨ν,by simp,t,ht⟩

namespace Layout
variable (h : Layout p M R T)
include h

lemma hit {α : Pair} (hν : Certain M ν) (ha : α ∈ ratios M)
    (hd : δ ∈ ({1,ν} : Finset (ZMod p))) (z t : ZMod p) :
    let u := z + ray t α
    let v := z + ray (-δ*t) α.swap
    ∃ k ∈ scales M ν, ∃ l ∈ scales M ν, k*u+l*v = z ∧ k*u^2+l*v^2 = z^2+δ*t^2 := by
  obtain ⟨⟨hi,hi'⟩,⟨hj,hj'⟩,_⟩ := factors ha
  have ha : (α.1:ZMod p)^2 ∈ raw M ν := by
    simpa only [one_mul] using raw_square hi hi' (mem_insert_self 1 {ν})
  have hb := raw_square hj hj' hd
  exact ⟨_,scale_mem hb ha,_,scale_mem ha hb,
    focus (h.nonzero hi hi') (h.nonzero hj hj') (hν.add_raw hb ha) z t⟩

omit h in
lemma centered {f : Dye p T} {c : Fin T}
    (hx : Short (2*R) (x-peg p M R c))
    (hy : Shaded M R f c (peg p M R c+y)) :
    ∃ a : ZMod p, Labeled M R f c a ∧ Short (6*R) (x+y-a) := by
  obtain ⟨a,ha,hh⟩ := hy
  refine ⟨_,ha,?_⟩
  have hg := hx.add hh
  rw [show x-peg p M R c+(peg p M R c+y-a)=x+y-a by ring] at hg
  exact hg.mono (by omega)

theorem aim {f : Dye p T} (hf : Painted M R f) (hν : Certain M ν) (c : Fin T)
    (x y : ZMod p) :
    ∃ H ∈ grid p R, ∃ k ∈ scales M ν, ∃ l ∈ scales M ν, ∃ a b u v : ZMod p,
      Labeled M R f c a ∧ Labeled M R f c b ∧ Short (6*R) (u-a) ∧ Short (6*R) (v-b) ∧
      k*u+H+l*v=x ∧ k*u^2+l*v^2=y := by
  obtain ⟨H,hH,hh⟩ := grid_cover h (x-peg p M R c)
  rw [sub_right_comm] at hh
  obtain ⟨δ,hd,t,ht⟩ := hν.branch h.prime_lt (y-(x-H)^2)
  obtain ⟨α,ha,hu,hv⟩ := hf c t (-δ*t)
  obtain ⟨a,ha',hai⟩ := centered hh hu
  obtain ⟨b,hb',hbi⟩ := centered hh hv
  obtain ⟨k,hk,l,hl,hx,hy⟩ := h.hit hν ha hd (x-H) t
  refine ⟨H,hH,k,hk,l,hl,_,_,_,_,ha',hb',hai,hbi,?_,?_⟩
  · linear_combination hx
  linear_combination hy - ht

end Layout

end Erdos749.Dial
