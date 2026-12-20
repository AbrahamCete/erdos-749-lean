import Erdos749.TrellisSupply

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Dial
open Trellis

open scoped BigOperators
open Function
variable {a b c d e f g i j k l m n p q r s t u v w M T R : ℕ}
variable {x y z : ZMod p}

/-- Cyclic distance at most r from zero, in additive form. -/
def Short (r : ℕ) (x : ZMod p) :=
  ∃ a b : ℕ, a ≤ r ∧ b ≤ r ∧ x = (a:ZMod p) - b

namespace Short

lemma zero (p r : ℕ) : Short r (0:ZMod p) :=
  ⟨0,0,Nat.zero_le _,Nat.zero_le _,by simp⟩

lemma nat (p : ℕ) (h : a ≤ r) : Short r (a:ZMod p) :=
  ⟨a,0,h,Nat.zero_le _,by simp⟩

lemma mono (hx : Short r x) (h : r ≤ s) : Short s x := by
  obtain ⟨a,b,ha,hb,hx⟩ := hx
  exact ⟨a,b,ha.trans h,hb.trans h,hx⟩

lemma neg (hx : Short r x) : Short r (-x) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hx
  exact ⟨b,a,hb,ha,neg_sub ..⟩

lemma add (hx : Short r x) (hy : Short s y) : Short (r+s) (x+y) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hx
  obtain ⟨c,d,hc,hd,rfl⟩ := hy
  exact ⟨a+c,b+d,Nat.add_le_add ha hc,Nat.add_le_add hb hd,by push_cast;abel⟩

lemma sub (hx : Short r x) (hy : Short s y) : Short (r+s) (x-y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

lemma scale (hx : Short r x) (k : ℕ) : Short (k*r) ((k:ZMod p)*x) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hx
  exact ⟨k*a,k*b,Nat.mul_le_mul_left k ha,Nat.mul_le_mul_left k hb,by
    simp only [Nat.cast_mul,mul_sub]⟩

lemma twice (hx : Short r x) : Short (2*r) (2*x) := by simpa using hx.scale 2

lemma swap (hx : Short r (x-y)) : Short r (y-x) := by simpa using hx.neg

lemma via (hx : Short r (x-y)) (hy : Short s (y-z)) : Short (r+s) (x-z) := by
  simpa only [sub_add_sub_cancel] using hx.add hy

lemma ordinary (h : a+b < p) (h' : r ≤ b)
    (hx : Short r (a:ZMod p)) : a ≤ r := by
  obtain ⟨i,j,hi,hj,he⟩ := hx
  have hh : ((a+j:ℕ):ZMod p) = (i:ZMod p) := by
    rw [Nat.cast_add]; exact eq_sub_iff_add_eq.mp he
  have := ((ZMod.natCast_eq_natCast_iff ..).mp hh).eq_of_lt_of_lt (by omega) (by omega)
  omega

lemma lift (hx : Short r x) : ∃ k < 2*r+1, x+r = (k:ZMod p) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hx
  exact ⟨a+(r-b),by omega,by rw [Nat.cast_add,Nat.cast_sub hb];abel⟩

lemma count (p r : ℕ) [NeZero p] : (univ.filter (Short r : ZMod p → Prop)).card ≤ 2*r+1 := by
  let Y := (range (2*r+1)).image (Nat.cast : ℕ → ZMod p)
  apply le_trans _ (show Y.card ≤ 2*r+1 from card_image_le.trans (card_range _).le)
  apply card_le_card_of_injOn (fun x => x+(r:ZMod p))
  · intro x hx
    obtain ⟨k,hk,he⟩ := (mem_filter.mp hx).2.lift
    exact mem_image.mpr ⟨k,mem_range.mpr hk,he.symm⟩
  exact fun _ _ _ _ h => add_right_cancel h

end Short

structure Layout (p M R T : ℕ) : Prop where
  many : 1 ≤ T
  large : (10^8*T^128)^2 ≤ M
  base : 1024 ≤ M
  ink : T ≤ M
  room : M ≤ R
  fits : M^48*R ≤ p
  dense : p ≤ 2*M^48*R

namespace Layout
variable (h : Layout p M R T)
include h

lemma pos : 0 < M := lt_of_lt_of_le (by decide : 0 < 1024) h.base
lemma rpos : 0 < R := h.pos.trans_le h.room

lemma ample {e : ℕ} (he : e < 48) : M^e < p :=
  lt_of_lt_of_le (Nat.pow_lt_pow_right (by have := h.base;omega) he)
    ((Nat.le_mul_of_pos_right _ h.rpos).trans h.fits)

lemma lt : M < p := by simpa using h.ample (by decide : 1 < 48)

lemma double : 2 < p := by have := h.lt; have := h.base;omega

lemma wide : 4*R < p := by
  have hh : 4 < M^48 :=
    (show 4 < M by have := h.base;omega).trans_le (Nat.le_self_pow (by decide) _)
  exact (Nat.mul_lt_mul_of_pos_right hh h.rpos).trans_le h.fits

lemma expand {a b c : ℕ} (ha : a ≤ M^b) (hc : b < c) : 1024*a ≤ M^c := by
  calc
    _ ≤ M*M^b := Nat.mul_le_mul h.base ha
    _ = M^(b+1) := by rw [pow_succ,mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right h.pos hc

end Layout

end Erdos749.Dial
