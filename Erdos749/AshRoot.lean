import Erdos749.AshRadix

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Ash
open Cedar Juniper

variable {a b c d e f g h i j k l m n p q r s t u v w x y z R H L N M : ℕ}

/-!
Expense for a bit octave with t units of available alphabet and
s units of entropy. The intermediate cutoff balances the two rows.
-/

open Fir (height stage)

def gap (t j : ℕ) := t-j+1
def root (t s : ℕ) := (t/s).sqrt+1

lemma root_pos (t s : ℕ) : 0 < root t s := Nat.succ_pos _

lemma root_low (t : ℕ) (hs : 0 < s) : t ≤ s*(root t s)^2 := by
  rw [mul_comm,pow_two]
  exact ((Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_sqrt _)).le

lemma root_high (hs : 0 < s) (ht : s ≤ t) : s*(root t s)^2 ≤ 4*t := by
  have hp := Nat.sqrt_pos.mpr ((Nat.one_le_div_iff hs).mpr ht)
  let a := (t/s).sqrt
  have hh : root t s ≤ 2*a := by unfold root a;omega
  apply (Nat.mul_le_mul_left s (Nat.pow_le_pow_left hh 2)).trans
  rw [mul_pow,pow_two a, show s*(2^2*(a*a))=4*(s*(a*a)) by ring]
  exact Nat.mul_le_mul_left 4 ((Nat.mul_le_mul_left _ (Nat.sqrt_le _)).trans (Nat.mul_div_le ..))

lemma load (ht : 32 ≤ t) (hn : 16*t+k ≤ r*k) :
    16*(height t)^3*2^k ≤ (2^r)^k := by
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16
    (Nat.pow_le_pow_left (Fir.short ht).le 3))).trans
  rw [show 16=2^4 by decide,← pow_mul,← pow_add,← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma quota (ht : 32 ≤ t) (hs : s = gap t j) (hz : z = root t s) :
    16*(height t)^3*2^(64*z^2) ≤ (2^(rank t j))^(64*z^2) ∧
    16*(height t)^3*2^(64*z) ≤ (2^(s*z+1))^(64*z) := by
  have hx : 0 < s := by rw [hs,gap];omega
  have he : t ≤ s*z^2 := by rw [hz]; exact root_low _ hx
  have hh : s+4 ≤ 4*(rank t j) := by rw [hs,gap,rank];omega
  constructor <;> apply load ht
  · linarith only [he,Nat.mul_le_mul_right (z^2) hh]
  · linarith only [he,Nat.zero_le t]

lemma income (ht : 32 ≤ t) (hs : s = gap t j) (hz : z = root t s)
    (he : 2^((t-j+10)*2^j) ≤
      (4*2^(rank t j))^(2*2^j) * (4*2^(s*z+1))^a * (4*height t)^b) :
    2^j ≤ 16*z*a ∨ 2^j ≤ 16*z^2*b := by
  have hh : 4*height t ≤ 2^(3*t) := by
    refine (Nat.mul_le_mul_left 4 (Fir.short ht).le).trans ?_
    rw [show 4=2^2 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h := he.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _))
  rw [show 4=2^2 by decide,←pow_add,←pow_mul,←pow_add,←pow_mul,←pow_mul,
    ←pow_add,←pow_add] at h
  have hx := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  have hd : 4*(2+rank t j)+s ≤ 2*(t-j+10) := by rw [hs,rank,gap];omega
  have h₀ : 0 < s := by rw [hs,gap];omega
  have hu : 2+(s*z+1) ≤ 4*s*z := by
    have hh : 0 < z := hz.symm ▸ root_pos ..
    rw [mul_assoc]
    have := Nat.mul_pos h₀ hh
    omega
  have hw : t ≤ s*z^2 := by rw [hz];exact root_low _ h₀
  by_contra! h
  linarith only [Nat.mul_lt_mul_of_pos_left h.1 h₀,
    Nat.mul_lt_mul_of_pos_left h.2 h₀, hx, Nat.mul_le_mul_right (2^j) hd,
    Nat.mul_le_mul_right a hu,Nat.mul_le_mul_right b hw,Nat.zero_le (s*z^2*b)]

end Erdos749.Ash
