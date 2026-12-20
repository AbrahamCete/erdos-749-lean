import Erdos749.SpliceLane

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Splice
open Trellis Harbor

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}

abbrev Ports := Fin 2 × Fin 2

lemma port_card : Fintype.card Ports = 4 := by simp [Ports]

lemma zero_pass (x : Word m) : pass x 0 = 0 := by
  have hh := x.val_lt
  simp [pass, not_le.mpr hh]

lemma high_add (h : u+v = m) (x : Word m) (r : Word v) :
    top u v (x+join m (0:Word u) r) = top u v x + r := by
  rw [top_sum h.le, bot_join h, top_join h, zero_pass, Nat.cast_zero, add_zero]

lemma join_add (h : u+v = m) (x : Word u) (y z : Word v) :
    join m x (y+z) = join m x y + join m (0:Word u) z := by
  apply word_ext h
  · rw [bot_sum (by omega), bot_join h, bot_join h, bot_join h, add_zero]
  · rw [top_join h, high_add h, top_join h]

namespace Lane

variable (D : Lane n)

def offset (p : Ports) := join D.width (0:Word D.a)
  ((p.1.val:Word (n-D.b)) - (p.2.val:Word (n-D.b)))

lemma front_add (x y : ℕ) :
    ∃ p : Ports, D.front (x+y) = D.front x + D.front y + D.offset p := by
  obtain ⟨e,he,h⟩ := cut_add D.b n x y
  let f := pass (x:Word D.a) (y:Word D.a)
  refine ⟨(⟨e,he⟩,⟨f,pass_lt ..⟩),word_ext D.width_def ?_ ?_⟩
  · have hh : D.a ≤ D.width := Nat.le_add_right ..
    rw [offset,bot_sum hh,bot_sum hh,bot_join D.width_def,add_zero,front_low,front_low,
      front_low,Nat.cast_add]
  rw [offset, high_add D.width_def, top_sum D.width_def.le, front_high, front_high,
    front_high, front_low, front_low, h]
  dsimp [f]
  abel

lemma front_sum (h : (x:Word n) + y = z) :
    ∃ p : Ports, D.front x + D.front y = D.front z - D.offset p := by
  obtain ⟨p,hp⟩ := D.front_add x y
  exact ⟨p,eq_sub_iff_add_eq.mpr (hp.symm.trans (D.front_eq (by rwa [Nat.cast_add])))⟩

lemma body_add (x y : ℕ) :
    ∃ e : Fin 2, D.body (x+y) = D.body x + D.body y + (e.val:Word D.gap) := by
  obtain ⟨e,he,hh⟩ := cut_add D.a D.b x y
  exact ⟨⟨e,he⟩,hh⟩

lemma body_sum (h : (x:Word n) + y = z) :
    ∃ e : Fin 2, D.body x + D.body y = D.body z - (e.val:Word D.gap) := by
  obtain ⟨e,he⟩ := D.body_add x y
  exact ⟨e,eq_sub_iff_add_eq.mpr (he.symm.trans (D.body_eq (by rwa [Nat.cast_add])))⟩
end Lane

end Erdos749.Splice
