import Erdos749.DialBudget
import Erdos749.SquareClass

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

open Polynomial Erdos749.Packets.Lift

abbrev Form (p : ℕ) [Fact p.Prime] := Polynomial (ZMod p)

def spoil (a : ZMod p) (q : Form p) := q.roots.toFinset.biUnion (fun x => squareFiber (x/a))

lemma fresh {a : ZMod p} {q : Form p} (ha : a ≠ 0) (hq : q ≠ 0)
    (ht : x ∉ spoil a q) : q.eval (a*x^2) ≠ 0 := by
  intro he
  apply ht
  apply mem_biUnion.mpr
  refine ⟨_,Multiset.mem_toFinset.mpr ((mem_roots hq).mpr he),?_⟩
  apply mem_filter.mpr
  exact ⟨mem_univ _,(eq_div_iff ha).mpr (mul_comm _ _)⟩

lemma spoil_size (a : ZMod p) {q : Form p} (hq : q.natDegree ≤ 2) :
    (spoil a q).card ≤ 4 := by
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ 2 (fun _ _ => square_few _)).trans
  have hh : q.roots.toFinset.card ≤ 2 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' q).trans hq)
  rw [smul_eq_mul]
  omega

lemma choose_clean (hp : 7 < p) (S : Finset (Form p))
    (hf : ∀ q ∈ S, q.eval 1 ≠ 0 ∧ q.natDegree ≤ 2) (hs : 4*S.card+1 < p) :
    ∃ ν : ZMod p, ¬IsSquare ν ∧ ∀ q ∈ S, q.eval ν ≠ 0 := by
  obtain ⟨a,ha⟩ := FiniteField.exists_nonsquare (char_not_two hp)
  have hn : a ≠ 0 := fun h => ha (h.symm ▸ IsSquare.zero)
  have hh : (insert 0 (S.biUnion (spoil a))).card < (univ : Finset (ZMod p)).card := by
    rw [card_univ,ZMod.card]
    apply lt_of_le_of_lt (card_insert_le ..)
    have ht := card_biUnion_le (s:=S) (t:=spoil a) |>.trans
      (sum_le_card_nsmul _ _ 4 (fun q hq => spoil_size _ (hf q hq).2))
    rw [smul_eq_mul] at ht
    omega
  obtain ⟨t,_,ht⟩ := exists_mem_notMem_of_card_lt_card hh
  rw [mem_insert,not_or] at ht
  refine ⟨a*t^2,?_,fun q hq => fresh hn ?_ (fun h => ht.2 (mem_biUnion.mpr ⟨q,hq,h⟩))⟩
  · intro h
    apply ha
    simpa only [mul_div_cancel_right₀ _ (pow_ne_zero 2 ht.1)] using
      h.div (show IsSquare (t^2) from ⟨t,sq t⟩)
  intro h
  exact (hf q hq).1 (by rw [h,eval_zero])

end Erdos749.Dial
