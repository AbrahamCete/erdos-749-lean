import Erdos749.TwinBaseTriple

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade.TwinBase

/-! The second moment deletion budget is only needed before the
primary clock becomes active. In that band we allow two links. -/

variable {k l N p D : ℕ} [Fact p.Prime] (c : Clock)

def TwoRate (D k l : ℕ) :=
  3*(c.e*(k+l))+8+4*k ≤ (c.e-5)*k+2*(c.h*l)+2*(D*(k-l))

def hot (R : Row p) (k l : ℕ) := triples R k l (c.words k ×ˢ c.words l)

lemma budget (hN : k ≤ N) (hp : 2^D ≤ p) (hD : c.h ≤ D) (hl : l < k)
    (ht : c.Active k l → TwoRate c D k l) :
    Risk (space p N) (2^(4*k))
      (fun w => (hot c (extend w) k l).card ≤ 2^((c.e-5)*k)) := by
  by_cases ha : c.Active k l
  · let S := c.words k ×ˢ c.words l
    have H := (Nat.pow_le_pow_right (by decide : 0 < 2) hD).trans hp
    have hs : Bounded p k l S := by
      intro x hx
      exact ⟨(c.small _ _ (mem_product.mp hx).1).mono H,
        (c.small _ _ (mem_product.mp hx).2).mono H⟩
    have he := triple_total hN hs (fun _ hx => c.count hl.le ha hx)
    have hc : S.card ≤ 2^(c.e*(k+l)) := by
      rw [mul_add,pow_add,show S.card = _ from card_product _ _]
      exact Nat.mul_le_mul (c.upper k) (c.upper l)
    have hw : (6*c.s.width k l)*2^(c.h*l) ≤ 2^4 * 2^(c.e*(k+l)) := by
      have hh := Nat.div_mul_le_self (2*c.s.P k*c.s.P l) (c.s.D^l)
      change c.s.width k l * c.s.D^l ≤ 2*c.s.P k*c.s.P l at hh
      rw [Tagged.Scheme.P,Tagged.Scheme.P,mul_assoc,← pow_add,← mul_add,c.s.D_power] at hh
      change c.s.width k l * 2^(c.h*l) ≤ 2 * 2^(c.e*(k+l)) at hh
      rw [mul_assoc]
      omega
    apply Risk.markov (T := 2^((c.e-5)*k)) (f := fun w => (hot c (extend w) k l).card)
      (by positivity) _ (fun _ _ h => h)
    have pp := (Fact.out (p := p.Prime)).pos
    apply le_of_mul_le_mul_right _ (show 0 < (p^(k-l))^2*(2^(c.h*l))^2 by positivity)
    calc
      _ = ((∑ w ∈ space p N, (triples (extend w) k l S).card)*(p^(k-l))^2) *
            ((2^(c.h*l))^2*2^(4*k)) := by unfold hot S; ring
      _ ≤ S.card*(6*c.s.width k l)^2*(space p N).card * ((2^(c.h*l))^2*2^(4*k)) :=
        Nat.mul_le_mul_right _ he
      _ = S.card*((6*c.s.width k l)*2^(c.h*l))^2*2^(4*k)*(space p N).card := by ring
      _ ≤ 2^(c.e*(k+l))*(2^4 * 2^(c.e*(k+l)))^2*2^(4*k)*(space p N).card :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hc
          (Nat.pow_le_pow_left hw _)))
      _ = 2^(3*(c.e*(k+l))+8+4*k)*(space p N).card := by
        rw [mul_pow,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
        congr 2
        omega
      _ ≤ 2^((c.e-5)*k+2*(c.h*l)+2*(D*(k-l)))*(space p N).card :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (ht ha))
      _ = 2^((c.e-5)*k)*(space p N).card*(((2^D)^(k-l))^2*(2^(c.h*l))^2) := by
        rw [pow_add,pow_add,mul_comm 2 (c.h*l),mul_comm 2 (D*(k-l)),pow_mul _ (c.h*l),
          pow_mul _ (D*(k-l)),pow_mul _ D]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (Nat.pow_le_pow_left hp _) _))
  · apply Risk.sure
    intro w _
    have he : hot c (extend w) k l = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨hx,yz,hyz,hy,_⟩ := mem_filter.mp hx
      obtain ⟨hh,hne,_⟩ := mem_filter.mp hyz
      exact hne (c.pinned hl ha hx (mem_filter.mp (mem_product.mp hh).1).1 hy.1)
    rw [he,card_empty]
    exact Nat.zero_le _

end Erdos749.Cascade.TwinBase
