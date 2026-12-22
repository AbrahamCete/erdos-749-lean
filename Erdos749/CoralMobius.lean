import Erdos749.CoralParallel

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

variable {a b d h i j k l m n p r s t u v w D M N : ℕ}

namespace Pace

lemma clear.add {q : Pace} {L : Subfield S} {x y : S}
    (h : q.clear L x) (g : q.clear L y) : q.clear L (x+y) := by
  intro j; rw [map_add]; exact L.add_mem (h j) (g j)

lemma clear.mul {q : Pace} {L : Subfield S} {x y : S}
    (h : q.clear L x) (g : q.clear L y) : q.clear L (x*y) := by
  intro j; rw [map_mul]; exact L.mul_mem (h j) (g j)

end Pace

def frac {K : Type} [Field K] (a b c e x : K) := (a*x+b)/(c*x+e)

lemma reverse {K : Type} [Field K] {a b c e x : K}
    (h : a*e ≠ b*c) (hx : c*x+e ≠ 0) :
    (b - e * frac a b c e x)/(c * frac a b c e x - a) = x := by
  unfold frac
  have hn : c * ((a*x+b)/(c*x+e)) - a ≠ 0 := by
    intro he
    rw [sub_eq_zero,← mul_div_assoc,div_eq_iff hx] at he
    apply h; linear_combination -he
  rw [div_eq_iff hn]
  linear_combination -(div_mul_cancel₀ (a*x+b) hx)

namespace Rig

variable {p : Pattern d n} {q : Pace} (g : Rig p q)

def projective (a b c e : S) :=
  {x | c*x+e ≠ 0 ∧ g.ok false x ∧ g.ok true (frac a b c e x)}

/-- All nondegenerate projective incidences between the two profiles. -/
theorem projective_small {a b c e : S} (ha : a ∈ q.field d) (hb : b ∈ q.field d)
    (hc : c ∈ q.field d) (he : e ∈ q.field d) (h : a*e ≠ b*c) :
    (g.projective a b c e).Countable := by
  let f (z : Bool) (x : S) := if z then frac a b c e x else x
  let ctx := (q.orbitals d a ∪ q.orbitals d b) ∪ (q.orbitals d c ∪ q.orbitals d e)
  have hc' : ctx.card ≤ 4*d := by
    rw [show 4*d = d+d+(d+d) by omega]
    exact (card_union_le ..).trans (Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add (q.orbital_size ..) (q.orbital_size ..)))
      ((card_union_le ..).trans (Nat.add_le_add (q.orbital_size ..) (q.orbital_size ..))))
  refine g.parallel _ f ⟨ctx,hc',?_⟩ ?_
  · intro x hx z L hL hF
    have A := q.clear_of p.pos ha (L := L) fun y hy =>
      hL y (mem_union_left _ (mem_union_left _ hy))
    have B := q.clear_of p.pos hb (L := L) fun y hy =>
      hL y (mem_union_left _ (mem_union_right _ hy))
    have C := q.clear_of p.pos hc (L := L) fun y hy =>
      hL y (mem_union_right _ (mem_union_left _ hy))
    have E := q.clear_of p.pos he (L := L) fun y hy =>
      hL y (mem_union_right _ (mem_union_right _ hy))
    have X : q.clear L x := by
      cases z
      · exact hF
      · have ht := (B.sub (E.mul hF)).div ((C.mul hF).sub A)
        change q.clear L ((b - e * frac a b c e x)/(c * frac a b c e x - a)) at ht
        rwa [reverse h hx.1] at ht
    refine ⟨X.mem, ?_⟩
    rintro (_|_)
    · exact X
    · exact ((A.mul X).add B).div ((C.mul X).add E)
  · intro x hx z; cases z
    · exact hx.2.1
    · exact hx.2.2

end Rig

end Erdos749.Coral
