import Erdos749.CoralPattern

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

variable {a b d h i j k l m n p r s t u v w D M N : ℕ}

open Pattern

structure Rig (p : Pattern d n) (q : Pace) where
  c : Slot p.Row d (limit d) → S
  generic : Generic c
  scalar : ∀ j, c j ∈ q.field 1
  b : p.Row → S

namespace Pattern
variable (p : Pattern d n) (q : Pace)

def view (u : ℕ) (x : S) := q.action (p.back u) x

lemma view_end (x : S) : p.view q n x = x := by rw [view,p.back_end,q.action_one]

lemma view_zero {x : S} (hx : x ≠ 0) (h : x ∈ q.field d) : p.view q 0 x = 1 := by
  rw [view,p.back_zero]; exact q.action_top hx h

lemma view_ne (u : ℕ) {x : S} (hx : x ≠ 0) : p.view q u x ≠ 0 :=
  q.action_ne _ hx

lemma view_next (i : Fin n) {x : S} (hx : x ≠ 0) :
    p.view q i x = q.action (p.part i) (p.view q (i.val+1) x) := by
  rw [view,p.back_next,q.action_mul_poly hx]; rfl

lemma view_eq {x y : S} (hx : x ≠ 0) (hy : y ≠ 0) {i j : ℕ}
    (h : i ≤ j) (hj : j ≤ n) (he : p.view q j x = p.view q j y) :
    p.view q i x = p.view q i y := by
  induction j, h using Nat.le_induction with
  | base => exact he
  | succ k h ih =>
    let t : Fin n := ⟨k,hj⟩
    exact ih (by omega) ((p.view_next q t hx).trans
      ((congrArg (q.action (p.part t)) he).trans (p.view_next q t hy).symm))

end Pattern

namespace Rig

variable {p : Pattern d n} {q : Pace} (g : Rig p q)

def ok (b : Bool) (x : S) := x ≠ 0 ∧ x ∈ q.field d ∧
  ∀ i : Fin n, ∀ j : Fin (p.width i),
    q.value p.pos g.c (b,⟨i,j⟩) (p.view q (i.val+1) x) = g.b (b,⟨i,j⟩)

def stratum (b : Bool) (u : ℕ) (z : S) :=
  ∃ x, g.ok b x ∧ p.view q u x = z

lemma main {b : Bool} {u : ℕ} {z : S} (h : g.stratum b u z) : z ≠ 0 ∧ z ∈ q.field d := by
  obtain ⟨x,hx,rfl⟩ := h
  exact ⟨p.view_ne q _ hx.1,q.action_cell hx.2.1 _⟩

lemma lower {b : Bool} {i : Fin n} {z : S} (h : g.stratum b (i.val+1) z) :
    g.stratum b i (q.action (p.part i) z) := by
  obtain ⟨x,hx,rfl⟩ := h
  exact ⟨x,hx,p.view_next q i hx.1⟩

lemma ready {b : Bool} {i : Fin n} {z : S} (h : g.stratum b (i.val+1) z)
    (j : Fin (p.width i)) :
    q.value p.pos g.c (b,⟨i,j⟩) z = g.b (b,⟨i,j⟩) := by
  obtain ⟨x,hx,rfl⟩ := h
  exact hx.2.2 i j

end Rig

end Erdos749.Coral
