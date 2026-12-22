import Erdos749.OrchardGrowth
import Mathlib.Algebra.Group.ForwardDiff

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {a b c d e f g h i j k l m n q r s t u v w x y z R H L N M : ℕ}

/-! Colliding initial elementary symmetric coefficients.
The order R is allowed to grow, not fixed beforehand. -/

variable {A B : Finset ℕ}

def mass (A : Finset ℕ) (i : ℕ) := ∑ S ∈ A.powersetCard i, ∏ a ∈ S, a

lemma mass_le (ha : A ⊆ range r) (i : ℕ) : mass A i ≤ r^(2*i) := by
  have hc : A.card ≤ r := (card_le_card ha).trans_eq (card_range _)
  have he : (A.powersetCard i).card ≤ r^i :=
    (card_powersetCard ..).le.trans ((Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left hc _))
  refine le_trans (sum_le_sum (g := fun _ => r^i) ?_) ?_
  · intro S hs
    obtain ⟨hl,hr⟩ := mem_powersetCard.mp hs
    exact (prod_le_pow_card _ _ r (fun _ hx => (mem_range.mp (ha (hl hx))).le)).trans_eq
      (by rw [hr])
  rw [sum_const,smul_eq_mul,two_mul,pow_add]
  exact Nat.mul_le_mul_right _ he

structure Match (r R : ℕ) (A B : Finset ℕ) : Prop where
  left : A ⊆ range r
  right : B ⊆ range r
  ne : A ≠ B
  size : A.card = B.card
  same : ∀ i ≤ R, mass A i = mass B i

lemma Match.flip (h : Match r R A B) : Match r R B A :=
  ⟨h.right,h.left,h.ne.symm,h.size.symm,fun i hi => (h.same i hi).symm⟩

lemma cheap (hR : 32 ≤ R) :
    (R^4+1)*((R^4)^(2*R)+1)^(R+1) < 2^(R^4) := by
  have hr : R^4 ≤ 2^(4*R) :=
    calc
      _ ≤ (2^R)^4 := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self)) _
      _ = _ := by rw [← pow_mul,mul_comm R]
  have hw : (R^4)^(2*R) ≤ 2^(8*R^2) := by
    refine (Nat.pow_le_pow_left hr _).trans_eq ?_
    rw [← pow_mul]; ring_nf
  have ha : R^4+1 ≤ 2^(4*R+1) := by rw [pow_succ 2]; have := Nat.one_le_two_pow (n:=4*R); omega
  have hb : (R^4)^(2*R)+1 ≤ 2^(8*R^2+1) := by
    rw [pow_succ 2]; have := Nat.one_le_two_pow (n:=8*R^2); omega
  refine lt_of_le_of_lt (Nat.mul_le_mul ha (Nat.pow_le_pow_left hb (R+1))) ?_
  rw [← pow_mul,← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  have hx : 1 ≤ R := by omega
  have h1 : R ≤ R^2 := Nat.le_self_pow (by decide) _
  have h2 : R^2 ≤ R^3 := Nat.pow_le_pow_right hx (by decide)
  nlinarith [Nat.mul_le_mul_right (R^3) hR]

lemma match_of (hr : 0 < r)
    (h : (r+1)*(r^(2*R)+1)^(R+1) < 2^r) :
    ∃ A B, Match r R A B := by
  let T := (range r).powerset
  have hh (A : T) : A.val ⊆ range r := mem_powerset.mp A.property
  have hc (A : T) : A.val.card < r+1 :=
    Nat.lt_succ_of_le ((card_le_card (hh A)).trans_eq (card_range _))
  have hm (A : T) (i : Fin (R+1)) : mass A.val i < r^(2*R)+1 :=
    Nat.lt_succ_of_le ((mass_le (hh A) i).trans
      (Nat.pow_le_pow_right hr (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ i.isLt))))
  let C := Fin (r+1) × (Fin (R+1) → Fin (r^(2*R)+1))
  let f : T → C := fun A => (⟨_,hc A⟩,fun i => ⟨_,hm A i⟩)
  have ht : Fintype.card C < Fintype.card T := by
    simpa [C,T,Fintype.card_fun] using h
  obtain ⟨A,B,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f ht
  exact ⟨A.val,B.val,hh A,hh B,fun e => hne (Subtype.ext e),
    congrArg Fin.val (congrArg Prod.fst he),
    fun i hi => congrArg (fun z : C => (z.2 ⟨i,Nat.lt_succ_of_le hi⟩).val) he⟩

theorem matching (hR : 32 ≤ R) : ∃ A B, Match (R^4) R A B :=
  match_of (by have : 0 < R := by omega
               positivity) (cheap hR)

end Erdos749.Cedar
