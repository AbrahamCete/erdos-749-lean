import Erdos749.TrellisCompanion

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis

open Function
variable {p d N q x y : ℕ}

def digits (p d n : ℕ) : Vec (ZMod p) d := fun i => ↑(n/p^i.val)

lemma read_tail (h : digits p d x = digits p d y) (ht : x/p^d = y/p^d) : x = y := by
  induction d with
  | zero => simpa using ht
  | succ d ih =>
    have hl := congrArg ZMod.val (congrFun h (Fin.last d))
    simp only [digits, Fin.val_last, ZMod.val_natCast] at hl
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at ht
    apply ih
    · exact funext fun i => congrFun h i.castSucc
    · rw [← Nat.mod_add_div (x/p^d) p, ← Nat.mod_add_div (y/p^d) p, hl, ht]

lemma digits_onto [NeZero p] (d : ℕ) :
    Surjective (fun n : Fin (p^d) => digits p d n) := by
  suffices Bijective (fun n : Fin (p^d) => digits p d n) from this.2
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨fun a b he => Fin.ext (read_tail he ?_), ?_⟩
  · rw [Nat.div_eq_of_lt a.isLt, Nat.div_eq_of_lt b.isLt]
  · simp [Vec, ZMod.card]

variable [NeZero p] [NeZero N]

def decode (p d : ℕ) (x : ZMod N) := digits p d x.val

omit [NeZero p] in
lemma decode_fibre (hN : N ≤ q*p^d) (z : Vec (ZMod p) d) :
    #{x : ZMod N | decode p d x = z} ≤ q := by
  have hh (x : ZMod N) : x.val / p^d < q := by
    have hp : 0 < p^d := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (NeZero.pos N) hN)
    exact (Nat.div_lt_iff_lt_mul hp).mpr (x.val_lt.trans_le hN)
  refine le_trans ?_ (card_range q).le
  apply card_le_card_of_injOn (fun x : ZMod N => x.val / p^d)
  · intro x _
    exact mem_range.mpr (hh x)
  · intro x hx y hy he
    exact ZMod.val_injective N (read_tail
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he)

omit [NeZero N] in
lemma decode_onto (hn : p^d ≤ N) : Surjective (decode p d (N := N)) := by
  intro z
  obtain ⟨x, hx⟩ := digits_onto (p := p) d z
  exact ⟨(x.val : ZMod N), by rw [decode, ZMod.val_natCast_of_lt (x.isLt.trans_le hn)]; exact hx⟩

lemma digit_carry (x y : ℕ) (d : ℕ) :
    ∃ c : Fin d → Bool,
      digits p d x + digits p d y = digits p d (x+y) - fun i => ((c i).toNat : ZMod p) := by
  refine ⟨fun i : Fin d => decide (p^i.val ≤ x % p^i.val + y % p^i.val), ?_⟩
  funext i
  simp only [digits, Pi.add_apply, Pi.sub_apply, Nat.add_div (pow_pos (NeZero.pos p) _)]
  split_ifs with h <;> simp [h]

omit [NeZero p] in
lemma word_wrap (a b : ZMod N) :
    ∃ c : Bool, a.val + b.val = (a+b).val + c.toNat * N := by
  rw [ZMod.val_add]
  by_cases h : a.val + b.val < N
  · exact ⟨false, by simp [Nat.mod_eq_of_lt h]⟩
  · have := a.val_lt
    have := b.val_lt
    refine ⟨true, ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    simp
    omega

end Erdos749.Trellis
