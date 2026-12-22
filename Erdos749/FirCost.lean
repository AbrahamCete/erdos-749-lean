import Erdos749.FirShatter

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Fir
open Cedar Juniper

variable {a b c d e f g h i j k l m n p q r s t u v w x y z R H L N M : ℕ}

/-!
Over fixed factor pool, the number of divisions needed for an octave
is proportional to t/(t-j+1). The total is harmonic, not quadratic.
-/

def charge (t j : ℕ) := ∑ i ∈ range j, (t/(t-i)+1)

def bill (t j : ℕ) := stage t 0 + 1 + 196608*t*charge t j

def budget (t : ℕ) := 1048576 * t^2 * (Nat.log 2 t + 3)

lemma pace (hg : (t-j+1)*2^j ≤ 6*g) :
    stage t j ≤ g * (98304 * (t/(t-j+1)+1)) := by
  let d := t-j+1
  let x := t/d+1
  have hh : t ≤ x*d := ((Nat.div_lt_iff_lt_mul
    (by unfold d;omega : 0 < d)).mp (Nat.lt_succ_self _)).le
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16384 hh))
  exact le_trans (le_of_eq (by change 16384*(x*d)*2^j = 16384*x*(d*2^j);ring))
    ((Nat.mul_le_mul_left (16384*x) hg).trans_eq (by change _ = g * (98304*x);ring))

lemma carry (t j : ℕ) :
    2*t*2^(j+1)+2*(2*t) ≤ stage t j := by
  rw [stage,pow_succ]
  have hu := Nat.le_mul_of_pos_right t (by positivity : 0 < 2^j)
  linarith only [hu, Nat.zero_le t]

lemma partial_code (ht : 32 ≤ t) (hj : j ≤ t) :
    ∀ n ≤ 2^(stage t j), Short (height t) (bill t j) n := by
  induction j with
  | zero =>
    intro n hn
    have hh := hn.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))
    exact Short.pad (bits (tall (by omega)) hh) (Nat.le_add_right ..)
  | succ j ih =>
    obtain ⟨M,g,hg,hm⟩ := stamp ht hj
    have hh (n) (hn : n ≤ 2^(2*t*2^(j+1)+2*(2*t))) :=
      ih (by omega) n (hn.trans (Nat.pow_le_pow_right (by decide) (carry t j)))
    intro n hn
    have hn' := hn.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (pace hg))
    apply (Spruce.fallback hm hh hn').pad
    rw [bill,bill,charge,charge,sum_range_succ,show t-j=t-(j+1)+1 by omega]
    exact le_of_eq (by ring)

lemma dyadic (t k : ℕ) : ∑ i ∈ range (2^k), t/(i+1) ≤ t*(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh : ∑ i ∈ range (2^k), t/(2^k+i+1) ≤ t := by
      refine le_trans (sum_le_sum (g:=fun _ => t/(2^k)) (fun i _ =>
        Nat.div_le_div_left (by omega) (by positivity))) ?_
      simpa only [sum_const,card_range,smul_eq_mul] using Nat.mul_div_le t (2^k)
    rw [pow_succ,mul_two,sum_range_add]
    exact (Nat.add_le_add ih hh).trans_eq (by ring)

lemma complete_charge (t : ℕ) : charge t t ≤ t*(Nat.log 2 t+3) := by
  let k := Nat.log 2 t + 1
  have he : charge t t = (∑ i ∈ range t, t/(i+1)) + t := by
    rw [charge,sum_add_distrib,← sum_range_reflect (fun i => t/(i+1)) t,
      sum_const,card_range,smul_eq_mul,mul_one]
    exact congrArg (· + t) (sum_congr rfl fun i hi => by
      have := mem_range.mp hi
      rw [show t-1-i+1=t-i by omega])
  rw [he]
  have hh := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t).le
  refine (Nat.add_le_add_right ((sum_le_sum_of_subset_of_nonneg (range_mono hh)
    (fun _ _ _ => Nat.zero_le _)).trans (dyadic t k)) t).trans_eq ?_
  unfold k
  ring

lemma budgeted (ht : 1 ≤ t) : bill t t ≤ budget t := by
  rw [bill,stage,pow_zero,mul_one,budget]
  have he := Nat.mul_le_mul_left (196608*t) (complete_charge t)
  have hl : t ≤ t^2*(Nat.log 2 t+3) :=
    (Nat.le_pow (by decide : 0 < 2)).trans (Nat.le_mul_of_pos_right _ (by omega))
  linarith only [he,hl,ht]

theorem coding (ht : 32 ≤ t) : Nonempty (Code (height t) (height t) (budget t)) :=
  prepare (tall (by omega)) (by change 0 < budget t; unfold budget;positivity)
    fun n hn => (partial_code ht le_rfl _ hn).pad (budgeted (by omega))

end Erdos749.Fir
