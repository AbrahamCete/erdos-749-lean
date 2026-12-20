import Erdos749.DialRay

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

def Core (M R : ℕ) (c : Fin T) (z : ZMod p) :=
  ∃ d : ℕ, 0 < d ∧ d ≤ M^3 ∧
    Short (M^5*R) ((d:ZMod p)*(2*(z-peg p M R c)))

def Free (M R T : ℕ) (z : ZMod p) := ∀ c : Fin T, ¬Core M R c z

lemma order (ha : α ∈ ratios M) (hb : β ∈ ratios M) (he : α ≠ β) :
    α.2*β.1 < β.2*α.1 ∨ β.2*α.1 < α.2*β.1 := by
  apply lt_or_gt_of_ne
  intro h
  exact he (unique ha hb (by rw [mul_comm,mul_comm β.1,h]))

lemma determinant (ha : α ∈ ratios M) (hb : β ∈ ratios M) :
    α.2*β.1 - β.2*α.1 ≤ M^2 := by
  rw [sq]
  exact (Nat.sub_le ..).trans (Nat.mul_le_mul (factors ha).2.1.2 (factors hb).1.2)

namespace Layout
variable (h : Layout p M R T)
include h

omit [Fact p.Prime] in
lemma grow {i j : ℕ} (hij : i < j) : 1024*(M^i*R) ≤ M^j*R :=
  by rw [← mul_assoc];exact Nat.mul_le_mul_right _ (h.expand le_rfl hij)

omit [Fact p.Prime] in
lemma bump {i j : ℕ} (hij : i < j) : 2*M^i ≤ M^j :=
  by have := h.expand (le_refl (M^i)) hij;omega

lemma core_unique (ha : Core M R c₁ z) (hb : Core M R c₂ z) : c₁ = c₂ := by
  by_contra hc
  obtain ⟨d,hd,hu,hx⟩ := ha
  obtain ⟨e,he,hv,hy⟩ := hb
  have hh : 2*d*e ≤ M^12 := calc
    _ ≤ 2*M^3*M^3 := by gcongr
    _ = 2*M^6 := by ring
    _ ≤ _ := h.bump (by decide)
  apply h.spaced hc (by positivity : 0 < 2*d*e) hh
  have ht := (hy.scale d).sub (hx.scale e)
  rw [show ((↑(2*d*e:ℕ)):ZMod p)*(peg p M R c₁-peg p M R c₂) =
      d*(e*(2*(z-peg p M R c₂))) - e*(d*(2*(z-peg p M R c₁))) by push_cast;ring]
  apply ht.mono
  calc
    _ ≤ M^3*(M^5*R)+M^3*(M^5*R) := by gcongr
    _ = 2*(M^8*R) := by ring
    _ ≤ _ := by have := h.grow (by decide : 8 < 15);omega

lemma shared_core (ha : α ∈ ratios M) (hb : β ∈ ratios M)
    (he : β.2*α.1 < α.2*β.1)
    (hx : z ∈ around R (h.spoke c₁ x α)) (hy : z ∈ around R (h.spoke c₁ x β)) :
    Core M R c₁ z := by
  refine ⟨_,Nat.sub_pos_of_lt he,(determinant ha hb).trans
    (Nat.pow_le_pow_right h.pos (by decide)),?_⟩
  let X := 2*(z-peg p M R c₁)
  have ht := ((h.beside ha hx).scale β.1).sub ((h.beside hb hy).scale α.1)
  rw [show (((α.2*β.1-β.2*α.1:ℕ):ZMod p))*X =
    β.1*(α.2*X-α.1*(2*x)) - α.1*(β.2*X-β.1*(2*x)) by
      rw [Nat.cast_sub he.le];push_cast;ring]
  refine ht.mono ?_
  calc
    _ ≤ M*(28*M*R)+M*(28*M*R) := by
      have := (factors ha).1.2
      have := (factors hb).1.2
      gcongr
    _ = 56*(M^2*R) := by ring
    _ ≤ _ := by have := h.grow (by decide : 2 < 5);omega

lemma separate (ha : α ∈ ratios M) (hb : β ∈ ratios M)
    (hx : z ∈ around R (h.spoke c₁ x α)) (hy : z ∈ around R (h.spoke c₁ x β))
    (hf : Free M R T z) : α = β := by
  by_contra he
  apply hf c₁
  rcases order ha hb he with hlo|hhi
  · exact h.shared_core hb ha hlo hy hx
  exact h.shared_core ha hb hhi hx hy

end Layout

end Erdos749.Dial
