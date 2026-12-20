import Erdos749.DialCore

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

namespace Layout
variable (h : Layout p M R T)
include h

def Intrusion (h : Layout p M R T) (c : Fin T) (x : ZMod p) (e : Fin T) (α : Pair) :=
  c ≠ e ∧ ∃ z ∈ around R (h.spoke c x α), Core M R e z

lemma warning (ha : α ∈ ratios M) (hi : h.Intrusion c₁ x c₂ α) :
    ∃ d : ℕ, 0 < d ∧ d ≤ M^3 ∧
      Short (M^7*R) ((d:ZMod p) *
        ((α.2:ZMod p)*(2*(peg p M R c₂ - peg p M R c₁))-(α.1:ZMod p)*(2*x))) := by
  obtain ⟨_,z,hz,d,hd,hu,he⟩ := hi
  refine ⟨d,hd,hu,?_⟩
  have hh := ((h.beside ha hz).scale d).sub (he.scale α.2)
  rw [show (d:ZMod p)*(α.2*(2*(peg p M R c₂-peg p M R c₁))-α.1*(2*x)) =
    d*(α.2*(2*(z-peg p M R c₁))-α.1*(2*x)) - α.2*(d*(2*(z-peg p M R c₂))) by ring]
  apply hh.mono
  calc
    _ ≤ M^3*(28*M*R) + M*(M^5*R) := by have := (factors ha).2.1.2;gcongr
    _ = 28*(M^4*R)+M^6*R := by ring
    _ ≤ _ := by
      have := h.grow (by decide : 4 < 6)
      have := h.grow (by decide : 6 < 7)
      omega

lemma avoid (ha : α ∈ ratios M) (hb : β ∈ ratios M) (he : β.2*α.1 < α.2*β.1)
    (hi : h.Intrusion c₁ x c₂ α) (hj : h.Intrusion c₁ x c₂ β) : False := by
  obtain ⟨d,hd,hu,hx⟩ := h.warning ha hi
  obtain ⟨e,he',hv,hy⟩ := h.warning hb hj
  let k := α.2*β.1-β.2*α.1
  have hk : 0 < k := Nat.sub_pos_of_lt he
  have hv' : 2*d*e*k ≤ M^12 := calc
    _ ≤ 2*M^3*M^3*M^2 := by have : k ≤ M^2 := determinant ha hb;gcongr
    _ = 2*M^8 := by ring
    _ ≤ _ := h.bump (by decide)
  apply h.spaced (Ne.symm hi.1) (by positivity : 0 < 2*d*e*k) hv'
  have ht := (hx.scale (e*β.1)).sub (hy.scale (d*α.1))
  let X := peg p M R c₂-peg p M R c₁
  rw [show ((↑(2*d*e*k:ℕ)):ZMod p)*X =
      ((e*β.1:ℕ):ZMod p)*(d*(α.2*(2*X)-α.1*(2*x))) -
      ((d*α.1:ℕ):ZMod p)*(e*(β.2*(2*X)-β.1*(2*x))) by
        unfold k;push_cast [Nat.cast_sub he.le];ring]
  apply ht.mono
  calc
    _ ≤ M^3*M*(M^7*R)+M^3*M*(M^7*R) := by
      have := (factors ha).1.2
      have := (factors hb).1.2
      gcongr
    _ = 2*(M^11*R) := by ring
    _ ≤ _ := by have := h.grow (by decide : 11 < 15);omega

lemma entire (ha : α ∈ ratios M) (hb : β ∈ ratios M)
    (hi : h.Intrusion c₁ x c₂ α) (hj : h.Intrusion c₁ x c₂ β) : α = β := by
  by_contra ht
  rcases order ha hb ht with he|he
  · exact h.avoid hb ha he hj hi
  exact h.avoid ha hb he hi hj

def blocked (h : Layout p M R T) (c : Fin T) (x : ZMod p) :=
  univ.biUnion fun e => (ratios M).filter (h.Intrusion c x e)

lemma blocked_small (c : Fin T) (x : ZMod p) : (h.blocked c x).card ≤ T := by
  refine card_biUnion_le.trans
    ((sum_le_card_nsmul _ _ 1 ?_).trans (by simp))
  intro e _
  exact card_le_one.mpr (fun _ ha _ hb => h.entire (mem_filter.mp ha).1
    (mem_filter.mp hb).1 (mem_filter.mp ha).2 (mem_filter.mp hb).2)

def openSet (h : Layout p M R T) (c : Fin T) (x y : ZMod p) :=
  ratios M \ (h.blocked c x ∪ (h.blocked c y).image Prod.swap)

lemma open_size (c : Fin T) (x y : ZMod p) : M^2 ≤ 8*(h.openSet c x y).card := by
  have ht := (card_union_le (h.blocked c x) ((h.blocked c y).image Prod.swap)).trans
    (Nat.add_le_add (h.blocked_small ..) (card_image_le.trans (h.blocked_small ..)))
  have he := card_le_card (show ratios M ⊆ h.openSet c x y ∪
      (h.blocked c x ∪ (h.blocked c y).image Prod.swap) by
    intro a ha
    by_cases hz : a ∈ h.blocked c x ∪ (h.blocked c y).image Prod.swap
    · exact mem_union_right _ hz
    exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,hz⟩))
  have hv := he.trans (card_union_le ..)
  have hw := coprime_count M
  have hh : 16*T ≤ M^2 := by nlinarith [h.base,h.ink]
  omega

end Layout

end Erdos749.Dial
