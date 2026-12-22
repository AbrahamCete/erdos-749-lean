import Erdos749.AshOctave

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Ash
open Cedar Juniper

variable {a b c d e f g h i j k l m n p q r s t u v w x y z R H L N M : ℕ}

/-!
Weighted storage ledger. The cost of the i-th increment is still
present in exactly t-i larger octaves. The resulting square-root
sum telescopes, including the integer-rounding losses.
-/

open Fir (height stage)

lemma area (ht : 0 < t) (hs : 0 < s) :
    root t s + 4*(t*(s-1)).sqrt ≤ 4*(t*s).sqrt + 5 := by
  let a := (t*(s-1)).sqrt
  let b := (t*s).sqrt
  let c := (t/s).sqrt
  have ha : a*a ≤ t*(s-1) := Nat.sqrt_le _
  have hb : b*b ≤ t*s := Nat.sqrt_le _
  have hc : c*c*s ≤ t := (Nat.le_div_iff_mul_le hs).mp (Nat.sqrt_le _)
  have he : c*b ≤ t := by
    have hh : (c*b)^2 ≤ t^2 := by
      have hh := Nat.mul_le_mul_right t hc
      linarith only [Nat.mul_le_mul_left (c*c) hb,hh]
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hh
  have hl : c ≤ t := (Nat.sqrt_le_self _).trans (Nat.div_le_self ..)
  have h₀ : a ≤ b := Nat.sqrt_le_sqrt (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  have hh : t*s < (b+1)*(b+1) := Nat.lt_succ_sqrt _
  have hj : t*(s-1)+t=t*s := by rw [← Nat.mul_succ, Nat.succ_eq_add_one,Nat.sub_add_cancel hs]
  have hw : t ≤ (b+1-a) * (2*(b+1)) := by
    have hg : a*a + t ≤ (b+1)*(b+1) := by omega
    have hu : a+(b+1-a)=b+1 := by omega
    nlinarith only [hg,congrArg (fun x : ℕ => x*x) hu,sq_nonneg (b+1-a),
      congrArg (fun x : ℕ => x*(b+1-a)) hu]
  have hu : c*t ≤ (b+1-a)*(4*t) := by
    apply (Nat.mul_le_mul_left c hw).trans
    have h : c * (2*(b+1)) ≤ 4*t := by linarith only [he,hl]
    exact le_trans (le_of_eq (by ring : c*((b+1-a)*(2*(b+1))) =
      (b+1-a)*(c*(2*(b+1))))) (Nat.mul_le_mul_left _ h)
  have hi : c ≤ (b+1-a)*4 :=
    Nat.le_of_mul_le_mul_right (by rw [mul_assoc];exact hu) ht
  change c+1+4*a ≤ 4*b+5
  omega

lemma roots_partial (ht : 0 < t) (n : ℕ) :
    ∑ i ∈ range n, root t (i+1) ≤ 4*(t*n).sqrt+5*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hh := area ht (Nat.succ_pos n)
    rw [Nat.succ_eq_add_one,Nat.add_sub_cancel] at hh
    omega

lemma roots (ht : 0 < t) :
    ∑ i ∈ range t, root t (gap t (i+1)) ≤ 9*t := by
  have hh := roots_partial ht t
  rw [Nat.sqrt_eq,← sum_range_reflect (fun i => root t (i+1)) t] at hh
  apply le_trans _ (hh.trans_eq (by ring))
  exact le_of_eq (sum_congr rfl fun i h => by rw [gap,show t-(i+1) = t-1-i by omega])

lemma weights (f : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ range n, ∑ i ∈ range (j+1), f i =
      ∑ i ∈ range n, (n-i)*f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ,sum_range_succ]
    have he : ∑ i ∈ range n, (n+1-i)*f i =
        ∑ i ∈ range n, ((n-i)*f i + f i) :=
      sum_congr rfl (fun i hi => by
        have := mem_range.mp hi
        rw [show n+1-i=n-i+1 by omega,add_mul,one_mul])
    rw [he,sum_add_distrib,show n+1-n=1 by omega,one_mul,add_assoc]

lemma billed (ht : 0 < t) :
    ∑ j ∈ range t, bill t (j+1) ≤ 2^31*t^2 := by
  have he (i) (hi : i ∈ range t) :
      (t-i)*jump t (i+1) ≤ 33554432*(4*t)*root t (gap t (i+1)) := by
    have hp := mem_range.mp hi
    have hh : gap t (i+1)=t-i := by rw [gap]; omega
    rw [jump,hh]
    have hu := root_high (s:=t-i) (by omega) (by omega : t-i ≤ t)
    exact le_trans (le_of_eq (by ring : (t-i)*(33554432*(root t (t-i))^3) =
      33554432*((t-i)*(root t (t-i))^2)*root t (t-i)))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu))
  have hu := sum_le_sum he
  rw [← Finset.mul_sum] at hu
  have hh := hu.trans (Nat.mul_le_mul_left _ (roots ht))
  simp only [bill,sum_add_distrib,sum_const,card_range,smul_eq_mul,weights,stage,pow_zero,mul_one]
  have hz : t ≤ t^2 := Nat.le_pow (by decide)
  linarith only [hh,hz,ht]

end Erdos749.Ash
