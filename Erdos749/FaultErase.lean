import Erdos749.FaultLatency
import Erdos749.GroveExcess
import Erdos749.TorrentObstruction

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Fault
open Packets

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}
variable {A : Set ℕ} {R₀ : Finset (Finset ℕ)}

/-- Adversarial lists of streaming sets. Neither the messages nor the
decoders in different rows have to agree. -/
abbrev Lists := ℕ → Finset (Finset ℕ)

def Allowed (C : ℕ) (R : Lists) :=
  ∀ n : ℕ, (R n).card ≤ 2^(n/constant C) ∧ ∀ X ∈ R n, Delay X n (n/constant C)

def flagged (R : Lists) : Set ℕ :=
  {x | ∃ n, 4^(n-1) ≤ x ∧ x < 4^n ∧ x ∈ (R n).biUnion id}

variable {R : Lists}

def remain (A : Set ℕ) (R : Lists) := A \ flagged R

def detections (A : Set ℕ) (R : Lists) (n : ℕ) :=
  (bank (box A (4^n)) (R n)).biUnion id

lemma hit_price (hc : ∀ t, sumRep A t ≤ C) (hr : Allowed C R)
    (hn : 2^depth C ≤ n) :
    2^(n/constant C+n/constant C)*(detections A R n).card ≤ 2^n := by
  let b := n/constant C
  have hp := bank_panel (box_range A (4^n)) (hr n).1 (hr n).2
  have he : b+b+(b+b) ≤ n/2^depth C := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have hh : b*constant C ≤ n := Nat.div_mul_le_self ..
    unfold constant at hh
    convert hh using 1
    ring
  have hh := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) he)).trans
    (panel_volume (peak (fun t _ => hc t)) hn hp)
  rw [pow_add (2:ℕ) (b+b) (b+b),mul_assoc] at hh
  exact Nat.le_of_mul_le_mul_left hh (by positivity)

lemma raw (hc : ∀ t, sumRep A t ≤ C) (n : ℕ) :
    (box A (4^n)).card ≤ (C+1)*2^n := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow,← pow_mul,mul_comm n,pow_mul 2 2 n]
  refine (Grove.clean_size hc _).trans ?_
  rw [mul_comm _ C,← mul_assoc]
  exact Nat.mul_le_mul_right _ (by nlinarith)

lemma segment_price (hc : ∀ t, sumRep A t ≤ C) (hr : Allowed C R)
    (hn : 2*2^depth C ≤ n) (hi : n/2 < i) :
    2^(n/constant C)*(detections A R i).card ≤ 2*2^i := by
  let z := constant C
  have hz : 0 < z := by unfold z constant;positivity
  have hv : n/z ≤ i/z+i/z+1 := by
    have hu := (Nat.div_lt_iff_lt_mul hz).mp (Nat.lt_succ_self (i/z))
    rw [Nat.succ_eq_add_one,add_mul,one_mul] at hu
    have hh : n/z < i/z+i/z+2 := (Nat.div_lt_iff_lt_mul hz).mpr (by
      rw [add_mul,add_mul];omega)
    omega
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hv)).trans
  rw [pow_succ,mul_comm _ 2,mul_assoc]
  exact Nat.mul_le_mul_left _ (hit_price hc hr (by omega : 2^depth C ≤ i))

end Erdos749.Fault
