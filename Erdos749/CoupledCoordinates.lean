import Erdos749.CoupledPoint

open Finset Real Erdos749.Tagged Erdos749.Tagged.Scheme
open scoped Classical
noncomputable section
namespace Erdos749.Coupled.Plan

/-! The far band does not promise distinct lower primes. Pay for the
first lower word only; all upper words still have independent shifts. -/

variable (P : Plan) {k l N : ℕ}

def nLow (k l : ℕ) := if P.Wide k l then P.s.g+1 else 1
def lower (i : Fin (P.nLow k l)) : Fin (P.s.g+1) :=
  Fin.castLE (by unfold nLow; split <;> omega) i

def Separated (F : P.s.Batch k l) :=
  Function.Injective (fun i => (F i).1.1) ∧
  (P.Wide k l → Function.Injective (fun i => (F i).2.1))

lemma lower_inj {F : P.s.Batch k l} (hc : P.Separated F) :
    Function.Injective (fun i => (F (P.lower (k := k) (l := l) i)).2.1) := by
  intro i j h
  by_cases hw : P.Wide k l
  · exact Fin.ext (congrArg (fun z : Fin (P.s.g+1) => z.val) (hc.2 hw h))
  · have := i.isLt
    have := j.isLt
    have hh : P.nLow k l = 1 := ite_eq_right hw
    exact Fin.ext (by omega)

abbrev Pin (k l : ℕ) := (Fin (P.s.g+1) × Fin k) ⊕ (Fin (P.nLow k l) × Fin l)
def whereAt (F : P.s.Batch k l) : P.Pin k l → Address
  | .inl (j,i) => (k,(F j).1.1,i)
  | .inr (j,i) => (l,(F (P.lower j)).2.1,i)

lemma pin_size (k l : ℕ) : (P.s.g+1)*k + P.nLow k l*l = P.pinsLength k l := by
  unfold nLow pinsLength length
  split <;> ring

lemma pin_count (k l : ℕ) : Fintype.card (P.Pin k l) = P.pinsLength k l := by
  simp only [Pin,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,P.pin_size]

lemma whereAt_inj {F : P.s.Batch k l} (hl : l < k) (hc : P.Separated F) :
    Function.Injective (P.whereAt F) := by
  rintro (⟨a,i⟩|⟨a,i⟩) (⟨b,r⟩|⟨b,r⟩) he <;> simp only [whereAt,Prod.mk.injEq,true_and] at he
  · have := hc.1 he.1
    have := Fin.ext he.2
    congr 2
  · exact (hl.ne' he.1).elim
  · exact (hl.ne he.1).elim
  · have := P.lower_inj hc he.1
    have := Fin.ext he.2
    congr 2

lemma slot {F : P.s.Batch k l} (hl : l < k) (hN : k ≤ N)
    (hm : ∀ j, F j ∈ P.s.links k l) : ∀ i, P.whereAt F i ∈ P.s.slots N := by
  rintro (⟨a,i⟩|⟨a,i⟩)
  · exact P.s.slot (mem_product.mp (hm a)).1 hN i
  · exact P.s.slot (mem_product.mp (hm (P.lower a))).2 (hl.le.trans hN) i

abbrev Aux (k l : ℕ) := (Fin (P.s.g+1) → ℕ) × (Fin (P.nLow k l) → ℕ)
def classes (k l : ℕ) : Finset (P.Aux k l) :=
  tuples (P.u.shell k) (P.s.g+1) ×ˢ tuples (P.u.shell l) (P.nLow k l)
def Realizes (d : P.Assignment) (F : P.s.Batch k l) (a : P.Aux k l) :=
  (∀ i, P.point d k (F i).1.1 (a.1 i) = (F i).1) ∧
  (∀ i, P.point d l (F (P.lower i)).2.1 (a.2 i) = (F (P.lower i)).2)

lemma classes_card (k l) : (P.classes k l).card ≤ 2^(P.u.e*P.pinsLength k l) := by
  rw [classes,card_product,tuples_card,tuples_card]
  apply le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (P.u.shell_size _) _)
    (Nat.pow_le_pow_left (P.u.shell_size _) _))
  rw [Scheme.P,Scheme.P,← pow_mul,← pow_mul,← pow_add,← P.pin_size]
  apply le_of_eq
  congr 1
  ring

end Erdos749.Coupled.Plan
