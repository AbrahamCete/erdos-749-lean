import Erdos749.TaggedExponent

/-! A primary log-prime alphabet and an auxiliary one living in the
tag slots of its triangular shear. The tag entropy is recovered by
a translated copy of the auxiliary alphabet for each primary prime. -/

open Finset Real Erdos749.Tagged
open scoped Classical
noncomputable section
namespace Erdos749.Coupled

structure Plan where
  s : Scheme
  u : Scheme
  gap : u.h+1 = s.t
  repair : u.e^2 + 20*u.h ≤ (s.h+s.t)*(u.h-2*u.e)
  flood : (s.e+u.e)*s.e + 20*s.h ≤ s.g*s.h*(u.h-u.e)

namespace Plan
variable (P : Plan)

def E := P.s.e+P.u.e
def W := P.s.h+P.s.t
def slack := P.u.h-P.u.e
def start := P.s.cutoff+P.u.start+P.W+100
def keep (k : ℕ) := 2^((P.E-7)*k)
def auxKeep (k : ℕ) := 2^((P.u.e-3)*k)
def base (k : ℕ) := P.s.B^k

lemma tags : P.s.T = 2*P.u.D := by
  rw [Scheme.T,← P.gap,pow_succ,mul_comm,Scheme.D]
lemma field : 2^P.W ≤ P.s.modulus := by
  rw [W,pow_add]
  exact P.s.p_lower
lemma E_le_W : P.E ≤ P.W := by
  unfold E W
  have := P.s.room
  have := P.u.room
  have := P.gap
  omega
lemma slack_add : P.slack+P.u.e = P.u.h :=
  Nat.sub_add_cancel (by have := P.u.room; omega)
lemma keep_pos (k) : 0 < P.keep k := by unfold keep; positivity
lemma aux_pos (k) : 0 < P.auxKeep k := by unfold auxKeep; positivity
lemma start_ge : 100 ≤ P.start := by unfold start; omega

variable {k l : ℕ}

lemma repair_scale (hk : P.start ≤ k) (h : P.u.Active k l) :
    P.u.e*l + P.u.e*(k+l) + 10*k ≤ P.u.h*l + P.W*(k-l) := by
  have hu := P.u.room
  have hs : P.u.e^2 + 20*P.u.h ≤ P.W*(P.u.h-2*P.u.e) := P.repair
  have hw : P.u.h ≤ P.W := by unfold W; have := P.gap; omega
  have hh : P.W ≤ k := by unfold start at hk; omega
  have hl : P.u.h*l ≤ 1 + P.u.e*(k+l) := h
  have hr : P.u.e^2 + 20*P.u.h + 2*P.W*P.u.e ≤ P.W*P.u.h := by
    rw [Nat.mul_sub] at hs
    have := Nat.mul_le_mul_left P.W hu.le
    rw [show 2*P.W*P.u.e = P.W*(2*P.u.e) by ring]
    omega
  have he : P.W*k ≤ P.W*(k-l) + P.W*l := by
    rw [Nat.mul_sub]
    omega
  have ha := Nat.mul_le_mul_right k hr
  zify at hu ha hl he hw hh ⊢
  have hb := mul_le_mul_of_nonneg_left hl
    (show (0:ℤ) ≤ (P.W:ℤ)+2*P.u.e-P.u.h by omega)
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < (P.u.h:ℤ)-P.u.e by omega)
  have hc' : (P.W:ℤ)+2*P.u.e-P.u.h ≤ 2*k := by omega
  have h₃ : (1:ℤ) ≤ P.u.h := by omega
  have : (0:ℤ) ≤ (P.u.h:ℤ)-P.u.e := by omega
  linarith only [ha,hb,hc',mul_le_mul_of_nonneg_right h₃ (show (0:ℤ) ≤ k by positivity),
    show (0:ℤ) ≤ P.u.e*k by positivity,mul_le_mul_of_nonneg_left he this]

def Wide (k l : ℕ) := P.s.e*k < P.s.h*l
def length (k l : ℕ) := if P.Wide k l then k+l else k
def pinsLength (k l : ℕ) := (k+l) + P.s.g*P.length k l

lemma main_scale (hk : P.start ≤ k) (h : P.s.Active k l) :
    P.E*l + 18*k ≤ P.slack * (P.s.g*P.length k l) := by
  have hm : P.E*P.s.e + 20*P.s.h ≤ P.s.g*P.s.h*P.slack := P.flood
  have hh : P.s.h*l ≤ 1 + P.s.e*P.length k l := by
    unfold length
    split
    · exact h
    · next hn =>
      have := le_of_not_gt hn
      omega
  have h₁ : k ≤ P.length k l := by unfold length; split <;> omega
  have he := P.E_le_W.trans (show P.W ≤ k by unfold start at hk; omega)
  have hp : 1 ≤ P.s.h := by have := P.s.room; omega
  apply le_of_mul_le_mul_left _ (show 0 < P.s.h from hp)
  linarith only [Nat.mul_le_mul_right (P.length k l) hm,Nat.mul_le_mul_left P.E hh,
    Nat.mul_le_mul_left P.s.h h₁,Nat.mul_le_mul_right k hp,he,Nat.zero_le k]

lemma pay (hk : P.start ≤ k) (hl : l < k) (h : P.s.Active k l) :
    (2^(P.s.e*(k+l))*P.s.T^(k+l)) * P.s.cost^P.s.g * 2^(P.u.e*P.pinsLength k l) *
      2^(3*k) ≤ P.keep k * P.u.D^(P.pinsLength k l) := by
  have hm := P.main_scale hk h
  have hs := P.s.cost_small (show P.s.cutoff ≤ k by unfold start at hk; omega)
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)))
  rw [P.s.T_power,P.u.D_power,keep,← pow_add,← pow_add,← pow_add,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by norm_num)
  rw [Nat.sub_mul,← P.gap]
  have hh : 7*k ≤ P.E*k := Nat.mul_le_mul_right _ (by
    unfold E; have := P.u.rate_pos; have := P.s.rate_pos; omega)
  suffices hx : P.s.e*(k+l)+(P.u.h+1)*(k+l)+k+P.u.e*P.pinsLength k l+3*k+7*k ≤
      P.E*k+P.u.h*P.pinsLength k l by omega
  have ha := congrArg (· * (P.s.g*P.length k l)) P.slack_add
  unfold pinsLength E at *
  linarith only [ha,hm,hl, Nat.zero_le k]

end Plan
end Erdos749.Coupled
