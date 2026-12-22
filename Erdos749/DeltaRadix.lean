import Erdos749.DeltaUnit

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Delta
open Orchard
open Trellis (mixed Bound meet mem_meet)
open Page (Covers)

variable {p n m q k d r i j N M : ℕ} [Fact p.Prime]

/-! The exact sequence Z/N → Z/(MN) → Z/M is enough. We do
not assume coprime radices, ignore carries, or round the period. -/

variable [NeZero M] [NeZero N]
variable {z : ZMod (M*N)} {x : ZMod M} {u : ZMod N}

def low (M N : ℕ) := ZMod.castHom (dvd_mul_right M N) (ZMod M)

def raise (M : ℕ) (u : ZMod N) : ZMod (M*N) := ((M*u.val : ℕ) : ZMod (M*N))

def high (M N : ℕ) (z : ZMod (M*N)) : ZMod N := (z.val / M : ℕ)

lemma low_natural (z : ZMod (M*N)) : low M N z = (z.val : ZMod M) := by
  unfold low
  rw [ZMod.castHom_apply,ZMod.natCast_val]

omit [NeZero M] [NeZero N] in
lemma raise_nat (a : ℕ) : raise M (a : ZMod N) = ((M*a : ℕ) : ZMod (M*N)) := by
  apply (ZMod.natCast_eq_natCast_iff ..).mpr
  rw [ZMod.val_natCast]
  exact (Nat.mod_modEq _ _).mul_left' M

omit [NeZero M] in
lemma raise_add (u v : ZMod N) : raise M (u+v) = raise M u + raise M v := by
  have he := raise_nat (M := M) (N := N) (u.val+v.val)
  rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,
    Nat.mul_add,Nat.cast_add] at he
  exact he

lemma raise_inj : Function.Injective (raise M (N := N)) := by
  intro u v he
  apply ZMod.val_injective
  exact Nat.ModEq.eq_of_lt_of_lt
    (Nat.ModEq.mul_left_cancel' (NeZero.ne M) ((ZMod.natCast_eq_natCast_iff ..).mp he))
    (ZMod.val_lt u) (ZMod.val_lt v)

omit [NeZero M] [NeZero N] in
lemma raised (u : ZMod N) : low M N (raise M u) = 0 := by
  rw [raise,map_natCast,Nat.cast_mul,ZMod.natCast_self,zero_mul]

lemma restore (hz : low M N z = 0) : raise M (high M N z) = z := by
  rw [low_natural,ZMod.natCast_eq_zero_iff] at hz
  rw [high,raise_nat,Nat.mul_div_cancel' hz,ZMod.natCast_zmod_val]

lemma recover (u : ZMod N) : high M N (raise M u) = u :=
  raise_inj (restore (raised u))

def join (x : ZMod M) (u : ZMod N) : ZMod (M*N) := x.val + raise M u

omit [NeZero N] in
lemma low_join (x : ZMod M) (u : ZMod N) : low M N (join x u) = x := by
  rw [join,map_add,raised,add_zero,map_natCast,ZMod.natCast_zmod_val]

lemma join_inj {x y : ZMod M} {u v : ZMod N} (h : join x u = join y v) :
    x = y ∧ u = v := by
  have he := congrArg (low M N) h
  rw [low_join,low_join] at he
  subst y
  exact ⟨rfl,raise_inj (add_left_cancel h)⟩

lemma residual {x y : ZMod M} (h : x+y = low M N z) :
    raise M (high M N (z-x.val-y.val)) = z - x.val - y.val := by
  apply restore
  rw [map_sub,map_sub,map_natCast,map_natCast,ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val,← h,add_sub_cancel_left,sub_self]

lemma join_eq {x y : ZMod M} {u v : ZMod N} (h : x+y = low M N z) :
    join x u + join y v = z ↔ u+v = high M N (z-x.val-y.val) := by
  rw [← (raise_inj (M := M) (N := N)).eq_iff,raise_add,residual h]
  unfold join
  constructor <;> intro he
  · rw [← he]; abel
  rw [show (x.val : ZMod (M*N)) + raise M u + (y.val + raise M v) =
    (raise M u+raise M v)+x.val+y.val by abel,he]; abel

end Erdos749.Delta
