import Erdos749.AshAmortize

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Ash
open Cedar Juniper

variable {a b c d e f g h i j k l m n p q r s t u v w x y z R H L N M : ℕ}

/-!
Allow each recursive switch to use its own spelling. Doubling a
bit length only adds the larger display budget to scratch.
-/

open Fir (height stage)

def scratch (t j : ℕ) :=
  (t+1)*(8*bill t 0+4) + ∑ i ∈ range j, (8*bill t (i+1)+4)

lemma scratch_step (t j : ℕ) :
    scratch t (j+1) = scratch t j+8*bill t (j+1)+4 := by
  rw [scratch,scratch,sum_range_succ]
  ring

lemma scratch_size (t j : ℕ) : bill t j+1 ≤ scratch t j := by
  cases j with
  | zero =>
    rw [scratch,sum_range_zero,add_zero]
    have := Nat.le_mul_of_pos_left (8*bill t 0+4) (by omega : 0 < t+1)
    omega
  | succ j => rw [scratch_step];omega

lemma total (ht : 32 ≤ t) : scratch t t ≤ 2^36*t^2 := by
  have hh : bill t 0 = 16384*t+1 := by simp [bill,stage]
  have hw := billed (t:=t) (by omega)
  rw [scratch,sum_add_distrib,← Finset.mul_sum,sum_const,card_range,smul_eq_mul,hh]
  linarith only [hw,ht,Nat.le_pow (a:=t) (by decide : 0 < 2)]

lemma twice (t j : ℕ) : stage t (j+1) = stage t j + stage t j := by
  rw [stage,stage,pow_succ];ring

lemma duration (hu : 1 ≤ u) :
    (2^u)^2 * (2*(2*2^(12*u)+1)) ≤ 2^(12*(u+u)) := by
  have hh := switch_duration (u:=u+u) (by omega)
  rw [show 6*(u+u)=12*u by ring,show 6*(u+u+(u+u))=12*(u+u) by ring] at hh
  exact le_trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)) 2)) hh

theorem travel (ht : 32 ≤ t) (hj : j ≤ t) :
    Switch (height t) (bill t j) (stage t j) (2^(stage t j)) (scratch t j)
      (2^(12*stage t j)) := by
  induction j with
  | zero =>
    let H := stage t 0
    have hp : H ≠ 0 := by unfold H stage;positivity
    have hh : H < 2^t := by simpa [H,stage] using Fir.narrow ht
    let e := Nat.log 2 H + 1
    have he : e ≤ t := Nat.log_lt_of_lt_pow (by omega) hh
    have hu : H ≤ 2^e := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) H).le
    have hv : 2^e ≤ H*2 :=
      (pow_succ 2 (Nat.log 2 H)).le.trans (Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 hp))
    obtain ⟨C⟩ := coding ht (Nat.zero_le _)
    intro U V n hU hV hx hy
    apply (switching C (Fir.tall (by omega)) e hU hV hx
      (hy.trans (Nat.pow_le_pow_right (by decide) hu))).pad
    · exact (Nat.mul_le_mul_right _ (Nat.succ_le_succ he)).trans (Nat.le_add_right ..)
    · apply Nat.pow_le_pow_right (by decide)
      change 6*2^e ≤ 12*H;omega
  | succ j ih =>
    obtain ⟨C⟩ := coding (j:=j) ht (by omega)
    have hB : bill t j ≤ bill t (j+1) := by rw [bill_step];omega
    intro U V n hU hV hx hy
    rw [twice,pow_add,← sq] at hy
    apply (Switch.extend (G:=stage t (j+1)) C (ih (by omega)) Nat.one_le_two_pow
      (scratch_size ..) hB (min_le_right ..) hU hV hx hy).pad
    · rw [scratch_step]
    · rw [twice]
      exact duration (Nat.succ_le_of_lt (by unfold stage;positivity))

theorem space (ht : 32 ≤ t) :
    Code.space (height t) (height t) (bill t t) ≤ 2^36*t^2 := by
  apply le_trans _ (total ht)
  apply Code.space_bound ((Nat.succ_pos _).trans_le (scratch_size ..))
  rw [←pow_mul,mul_comm (height t)]
  exact travel ht le_rfl

end Erdos749.Ash
