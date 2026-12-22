import Erdos749.BasinTabs

/-! A short transition followed by the strict price throughout
the rest of the supplied range. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Basin
open Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}
variable {R C J : ℕ}

open Erdos749.Reed

def cross (m c e : ℕ) := 6*(512*(3*(c*m / mild e)))
def tailCost (e : ℕ) := 6*(512*(3*arcCap e))
def selfCost (C e : ℕ) := 6*(6*(6*(arcCap e*C)))

variable [Fact P.Prime] [NeZero K] {a : ZMod P × ZMod P} {F : ℕ → Finset (ZMod P)}

lemma Invoice.mixed
    (p : Invoice m c X (rolled Y (P*K)) K a F C (2*endAt s e) (duty e s))
    (h : Window e s) (o : Opening e s P K m k) (hy : ∀ y ∈ Y, y < 2^s)
    (ht : t < 2*endAt s e) :
    Costs (PairAt (load X K a F) Y t) (cross m c e) := by
  apply sweep (fun y hy' => (hy y hy').trans_le o.high)
  intro v hv _ i hi
  rw [Nat.le_div_iff_mul_le (mild_pos h.start),mul_comm]
  exact (Nat.mul_le_mul_right _ (min_duty h v)).trans (p.history v (hv.trans_lt ht) i hi)

def clearAt (s e : ℕ) := 2^(s+65*amp e)

omit [Fact P.Prime] [NeZero K] in
lemma late_enough (h : Window e s) (o : Opening e s P K m k) (hv : t ≤ v + 515*(P*K))
    (ht : clearAt s e ≤ t) : 2^(s+64*amp e) ≤ v := by
  have hh : 2^(s+64*amp e)+515*(P*K) ≤ clearAt s e := by
    have := h.comfort
    have hp : 512*2^s ≤ 2^(s+64*amp e) :=
      Power.mul (le_refl (2^9)) (le_refl (2^s)) (by omega)
    have hq : 2*2^(s+64*amp e) ≤ clearAt s e :=
      Power.mul (le_refl (2^1)) (le_refl (2^(s+64*amp e))) (show
        1+(s+64*amp e) ≤ s+65*amp e by omega)
    have := o.low
    omega
  omega

lemma Invoice.distant
    (p : Invoice m c X (rolled Y (P*K)) K a F C (2*endAt s e) (duty e s))
    (h : Window e s) (o : Opening e s P K m k) (hy : ∀ y ∈ Y, y < 2^s)
    (hC : paid e c C) (ht : t < 2*endAt s e) (ht' : clearAt s e ≤ t) :
    Costs (PairAt (load X K a F) Y t) (tailCost e) := by
  apply sweep (fun y hy' => (hy y hy').trans_le o.high)
  intro v hv hvt i hi
  apply payable h hC o.depth
  simpa only [duty,ite_eq_left (late_enough h o hvt ht')] using p.history v (hv.trans_lt ht) i hi

end Erdos749.Basin
