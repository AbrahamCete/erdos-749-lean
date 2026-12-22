import Erdos749.HearthRound

open Finset Filter Real AdditiveCombinatorics Erdos749.Packets
open scoped Classical Topology BigOperators Pointwise ComplexConjugate
noncomputable section
namespace Erdos749.Hearth

variable {a b d i j k l m n N M P D L T K C U B z t x y u H : ℕ} {A S R : Set ℕ}
  {F G X W V : Finset ℕ}
/-! Expanding the window and changing the base of its exponential
potential. Only old terms have a nontrivial amplification cost. -/

def queue (S : Set ℕ) (M : ℕ) := {u | u ∈ S ∧ M ≤ u}

def gauge (F : Finset ℕ) (S : Set ℕ) (H M z : ℕ) :=
  pot (Ico H (2*M)) z F (queue S M)

lemma unlit (hF : F ⊆ range M) (hu : 2*M ≤ u) :
    load F u = 0 := by
  have he : ways F F u = 0 := ways_zero fun a ha b hb he => by
    have := mem_range.mp (hF ha)
    have := mem_range.mp (hF hb)
    omega
  simp [load, he]

lemma virgin (W : Finset ℕ) (hF : ∀ u ∈ W, load F u = 0)
    (hW : W ⊆ range U) (S : Set ℕ) (M z : ℕ) :
    pot W z F (queue S M) ≤ U + (box S U).card*z := by
  have hh : W.filter (· ∈ queue S M) ⊆ box S U := by
    intro u hu
    obtain ⟨hu,hh⟩ := mem_filter.mp hu
    exact mem_box.mpr ⟨mem_range.mp (hW hu),hh.1⟩
  have hw : W.card ≤ U := (card_le_card hW).trans_eq (card_range _)
  calc
    _ ≤ ∑ u ∈ W, (1 + (if u ∈ queue S M then 1 else 0)*z) := by
      refine sum_le_sum fun u hu => ?_
      unfold score
      rw [hF u hu]
      split <;> simp
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_mul,← card_filter]
      simp only [sum_const, smul_eq_mul, mul_one]
      exact Nat.add_le_add hw (Nat.mul_le_mul_right z (card_le_card hh))

lemma rise (hF : F ⊆ range M)
    (hc : ∀ u ≥ H, score F (queue S M) u ≤ d)
    (hg : gauge F S H M z ≤ 32*M)
    (hU : U = (4^d*2)*M) (hz : (box S (2*U)).card*(2*z) ≤ U) :
    pot (Ico H (2*U)) (2*z) F (queue S M) ≤ 19*U := by
  have ha : pot (Ico H (2*M)) (2*z) F (queue S M) ≤ 4^d * gauge F S H M z := by
    unfold gauge pot
    rw [mul_sum]
    refine sum_le_sum fun u hu => ?_
    rw [mul_pow]
    exact Nat.mul_le_mul_right _
      ((Nat.pow_le_pow_left (by decide : 2 ≤ 4) _).trans
        (Nat.pow_le_pow_right (by decide) (hc u (mem_Ico.mp hu).1)))
  have hb : pot (Ico (2*M) (2*U)) (2*z) F (queue S M) ≤ 2*U + U :=
    (virgin _ (fun u hu => unlit hF (mem_Ico.mp hu).1)
      (fun _ hu => mem_range.mpr (mem_Ico.mp hu).2) S _ _).trans (Nat.add_le_add_left hz _)
  have he : Ico H (2*U) ⊆ (Ico H (2*M)) ∪ (Ico (2*M) (2*U)) := by
    intro u hu
    simp only [mem_union,mem_Ico] at hu ⊢
    omega
  apply (sum_le_sum_of_subset he).trans
  apply le_trans (Nat.le.intro (sum_union_inter
    (f:=fun u => (2*z)^score F (queue S M) u)))
  change pot (Ico H (2*M)) (2*z) F (queue S M) +
    pot (Ico (2*M) (2*U)) (2*z) F (queue S M) ≤ _
  have hx : 4^d*(32*M) = 16*U := by rw [hU]; ring
  exact (Nat.add_le_add ha hb).trans (by have := Nat.mul_le_mul_left (4^d) hg; omega)

end Erdos749.Hearth
