import Erdos749.OrchardFields
import Erdos749.PageBasis
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Delta
open Orchard
open Trellis (mixed Bound meet mem_meet)
open Page (Covers)

variable {p n m q k d r i j N M : ℕ} [Fact p.Prime]

/-! Points of a cyclic projective plane. The subfields, Frobenius
maps and cardinalities come from the Wave 2 Orchard construction. -/

def period (p n : ℕ) := (p^n)^2+p^n+1

instance positive (p n : ℕ) : NeZero (period p n) := ⟨by unfold period; omega⟩

abbrev Circle (p n : ℕ) := ZMod (period p n)

def Live (n : ℕ) (x : Sky p) := x ∈ cell p (3*n) ∧ x ≠ 0

structure Wheel (p n : ℕ) [Fact p.Prime] where
  hn : 0 < n
  root : Sky p
  prim : IsPrimitiveRoot root (period p n)

variable {x y : Sky p} (W : Wheel p n)

lemma wheel (p : ℕ) [Fact p.Prime] (hn : 0 < n) : Nonempty (Wheel p n) := by
  have he : (↑(period p n) : ZMod p) = 1 := by
    simp [period,hn.ne']
  let : NeZero (↑(period p n) : ZMod p) := ⟨by rw [he]; exact one_ne_zero⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Sky p) (period p n)
  exact ⟨hn,z,hz⟩

lemma grow (hx : x ∈ cell p n) : x ∈ cell p (3*n) :=
  cell_grow (dvd_mul_left ..) hx

lemma turn3 (hx : x ∈ cell p (3*n)) :
    orbit p n (orbit p n (orbit p n x)) = x := by
  have := in_cell.mp hx
  rwa [show 3*n = n+(n+n) by omega,orbit,iterateFrobenius_add,
    RingHom.comp_apply,iterateFrobenius_add,RingHom.comp_apply] at this

lemma turn (hx : x ∈ cell p n) : orbit p n x = x := in_cell.mp hx

lemma Live.mul (hx : Live n x) (hy : Live n y) : Live n (x*y) :=
  ⟨(cell p _).mul_mem hx.1 hy.1,mul_ne_zero hx.2 hy.2⟩

lemma Live.div (hx : Live n x) (hy : Live n y) : Live n (x/y) :=
  ⟨(cell p _).div_mem hx.1 hy.1,div_ne_zero hx.2 hy.2⟩

lemma step (p : ℕ) [Fact p.Prime] (hn : 0 < n) : 0 < p^n-1 :=
  Nat.sub_pos_of_lt (one_lt_pow₀ (Fact.out : p.Prime).one_lt hn.ne')

lemma factors (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (p^n-1)*period p n + 1 = p^(3*n) := by
  have hp := Nat.one_le_pow n p (Fact.out : p.Prime).pos
  have h₃ : 0 < (p^n)^3 := by positivity
  rw [mul_comm 3,pow_mul,period,Nat.sub_mul,one_mul]
  have h : (p^n)^3 + (p^n)^2 + p^n = p^n*((p^n)^2+p^n+1) := by ring
  omega

lemma live_iff (hx : x ≠ 0) : Live n x ↔ (x^(p^n-1))^period p n = 1 := by
  rw [Live,and_iff_left hx,in_cell,orbit,iterateFrobenius_def,← factors, pow_succ,
    ← pow_mul,mul_eq_right₀ hx]

def Wheel.name (W : Wheel p n) (x : Sky p) : Circle p n :=
  if h : Live n x then (W.prim.eq_pow_of_pow_eq_one ((live_iff h.2).mp h)).choose else 0

lemma Wheel.key {W : Wheel p n} (hx : Live n x) :
    W.root ^ (W.name x).val = x^(p^n-1) := by
  let h := W.prim.eq_pow_of_pow_eq_one ((live_iff hx.2).mp hx)
  rw [name,dite_eq_left hx,ZMod.val_natCast,Nat.mod_eq_of_lt h.choose_spec.1]
  exact h.choose_spec.2

lemma Wheel.unique {W : Wheel p n} {a b : Circle p n}
    (h : W.root ^ a.val = W.root ^ b.val) : a = b :=
  ZMod.val_injective _ (W.prim.pow_inj a.val_lt b.val_lt h)

lemma Wheel.surj (z : Circle p n) : ∃ x : Sky p, Live n x ∧ W.name x = z := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (W.root^z.val) (step p W.hn)
  have h : x ≠ 0 := by
    intro he
    rw [he,zero_pow (step p W.hn).ne'] at hx
    exact (pow_ne_zero _ (W.prim.ne_zero (NeZero.ne _))) hx.symm
  have hl : Live n x := (live_iff h).mpr (by
    rw [hx,← pow_mul,mul_comm,pow_mul,W.prim.pow_eq_one,one_pow])
  exact ⟨x,hl,Wheel.unique (W:=W) ((Wheel.key hl).trans hx)⟩

lemma Wheel.product (hx : Live n x) (hy : Live n y) :
    W.name (x*y) = W.name x + W.name y := by
  apply Wheel.unique (W:=W)
  have hmod (k : ℕ) : W.root ^ (k % period p n) = W.root ^ k := by
    rw [W.prim.eq_orderOf,pow_mod_orderOf]
  rw [Wheel.key (hx.mul hy),ZMod.val_add,hmod,
    pow_add,Wheel.key hx,Wheel.key hy,mul_pow]

lemma Wheel.scalars (hx : Live n x) (hy : Live n y) :
    W.name x = W.name y ↔ x/y ∈ cell p n := by
  have h : W.name x = W.name y ↔ (x/y)^(p^n-1) = 1 := by
    rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ hy.2),← Wheel.key (W:=W) hx,
      ← Wheel.key (W:=W) hy]
    exact ⟨fun h => by rw [h],Wheel.unique (W:=W)⟩
  rw [h,in_cell,orbit,iterateFrobenius_def]
  nth_rw 2 [show p^n = p^n-1+1 from (Nat.sub_add_cancel (Nat.one_le_pow _ _
    (Fact.out : p.Prime).pos)).symm]
  rw [pow_succ,mul_eq_right₀ (div_ne_zero hx.2 hy.2)]

lemma Wheel.scale (hx : Live n x) (hy : y ∈ cell p n) (hy' : y ≠ 0) :
    W.name (y*x) = W.name x :=
  (W.scalars ((show Live n y from ⟨grow hy,hy'⟩).mul hx) hx).mpr
    (by rw [mul_div_cancel_right₀ _ hx.2]; exact hy)

end Erdos749.Delta
