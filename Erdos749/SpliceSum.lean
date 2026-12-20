import Erdos749.SplicePair

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Splice
open Trellis Harbor

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}

def pass (x y : Word u) := if 4^u ≤ x.val + y.val then 1 else 0

lemma pass_lt (x y : Word u) : pass x y < 2 := by unfold pass; split <;> decide

lemma bot_sum (h : u ≤ m) (x y : Word m) :
    bot u (x+y) = bot u x + bot u y := by
  have he := bot_cast h (x.val + y.val)
  rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at he
  exact he.trans (Nat.cast_add ..)

lemma bot_sub (h : u ≤ m) (x y : Word m) :
    bot u (x-y) = bot u x - bot u y := by
  rw [eq_sub_iff_add_eq, ← bot_sum h, sub_add_cancel]

lemma top_sum (h : u+v ≤ m) (x y : Word m) :
    top u v (x+y) = top u v x + top u v y + pass (bot u x) (bot u y) := by
  have he := top_cast h (x.val + y.val)
  rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at he
  rw [he, Nat.add_div (by positivity), Nat.cast_add, Nat.cast_add]
  simp only [pass, bot, top, ZMod.val_natCast]

lemma add_menu (h : u+v = m) (x y : Word m) (L : Word u) (R : Word v)
    (hl : bot u x + bot u y = L) (hr : top u v x + top u v y = R) :
    ∃ e : ℕ, e < 2 ∧ x+y = join m L (R+(e:Word v)) := by
  refine ⟨_,pass_lt (bot u x) (bot u y),word_ext h ?_ ?_⟩
  · rw [bot_sum (by omega), bot_join h, hl]
  · rw [top_sum h.le, hr, top_join h]

lemma meet_plus {G : Type} [AddCommGroup G] {s t : Finset G} {x y z : G} (hx : x ∈ s)
    (hy : y ∈ t) (h : x+y = z) : x ∈ meet s t z :=
  mem_meet.mpr ⟨hx,by rwa [← h,add_sub_cancel_left]⟩

lemma tensor_bound (h : u+v = m) {s s' : Finset (Word u)} {t t' : Finset (Word v)}
    (hs : Bound s s' a) (ht : Bound t t' b) :
    Bound (tensor m s t) (tensor m s' t') (a*b) := by
  intro z
  let X := meet (tensor m s t) (tensor m s' t') z
  apply le_trans _ (Nat.mul_le_mul_right b (hs (bot u z)))
  apply count_rows X (bot u)
  · intro x hx
    obtain ⟨ha,hb⟩ := mem_meet.mp hx
    have hu := (tensor_mem h).mp ha
    have hv := (tensor_mem h).mp hb
    exact mem_meet.mpr ⟨hu.1,by rw [← bot_sub (by omega)]; exact hv.1⟩
  intro p _
  let Y := top u v z - (pass p (bot u z - p) : Word v)
  apply le_trans _ (ht Y)
  apply card_le_card_of_injOn (top u v)
  · intro x hx
    obtain ⟨hw,he⟩ := mem_cell.mp hx
    obtain ⟨ha,hb⟩ := mem_meet.mp hw
    apply meet_plus ((tensor_mem h).mp ha).2 ((tensor_mem h).mp hb).2
    have gg := top_sum h.le x (z-x)
    rw [add_sub_cancel, bot_sub (by omega), he] at gg
    exact eq_sub_iff_add_eq.mpr gg.symm
  · intro x hx y hy he
    exact word_ext h ((mem_cell.mp hx).2.trans (mem_cell.mp hy).2.symm) he

end Erdos749.Splice
