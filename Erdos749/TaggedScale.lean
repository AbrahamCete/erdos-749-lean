import Erdos749.ShearLabels
import Mathlib.Algebra.Field.ZMod

/-!
Geometric shells with an independent tag alphabet. The first balance
bounds every fixed moment of a full-pool fibre, the second makes the
cost of thinning that pool summable.
-/

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Tagged

structure Scheme where
  g : ℕ
  h : ℕ
  t : ℕ
  e : ℕ
  mult : 2 ≤ g
  room : 2*e < h
  tag_pos : 0 < t
  rate_pos : 4 ≤ e
  moment : e*(2*h+t) ≤ h^2
  thin : e^2+8*h ≤ g*h*t

namespace Scheme
variable (s : Scheme)

def D := 2^s.h
def T := 2^s.t
def B := 2^(s.h+s.t+5)
def P (k : ℕ) := 2^(s.e*k)
def modulus :=
  (Nat.exists_prime_lt_and_le_two_mul (4*s.D*s.T)
    (by unfold D T; positivity)).choose

lemma field_size : s.modulus.Prime ∧ 4*s.D*s.T < s.modulus ∧ s.modulus ≤ 8*s.D*s.T := by
  obtain ⟨hp,hl,hr⟩ := (Nat.exists_prime_lt_and_le_two_mul (4*s.D*s.T)
    (by unfold D T; positivity)).choose_spec
  refine ⟨hp,hl,?_⟩
  have he : 8*s.D*s.T = 2*(4*s.D*s.T) := by ring
  rw [he]
  exact hr

instance field_prime : Fact s.modulus.Prime := ⟨s.field_size.1⟩
abbrev K := ZMod s.modulus

lemma D_pos : 0 < s.D := by unfold D; positivity
lemma T_pos : 0 < s.T := by unfold T; positivity
lemma P_pos (k) : 0 < s.P k := by unfold P; positivity
lemma B_pos : 0 < s.B := by unfold B; positivity
lemma p_pos : 0 < s.modulus := s.field_size.1.pos
lemma D_power (k : ℕ) : s.D^k = 2^(s.h*k) := by rw [D,← pow_mul]
lemma T_power (k : ℕ) : s.T^k = 2^(s.t*k) := by rw [T,← pow_mul]
lemma B_power (k : ℕ) : s.B^k = 2^((s.h+s.t+5)*k) := by rw [B,← pow_mul]
lemma p_lower : s.D*s.T ≤ s.modulus := by
  have he := s.field_size.2.1
  nlinarith
lemma p_upper : 4*s.modulus ≤ s.B := by
  have h := s.field_size.2.2
  have he : s.B = 32*s.D*s.T := by unfold B D T; rw [pow_add,pow_add]; norm_num; ring
  rw [he]
  nlinarith
lemma P_lt {k : ℕ} (hk : 0 < k) : s.P k < s.D^k := by
  rw [D_power]
  exact Nat.pow_lt_pow_right (by norm_num)
    (Nat.mul_lt_mul_of_pos_right (by have := s.room; omega) hk)

def Active (k l : ℕ) := s.h*l ≤ 1 + s.e*(k+l)

def width (k l : ℕ) := 2*s.P k*s.P l / s.D^l

lemma width_pos {k l : ℕ} (h : s.Active k l) : 0 < s.width k l := by
  apply Nat.div_pos _ (pow_pos s.D_pos _)
  rw [D_power,P,P,show 2*2^(s.e*k) = 2^(1+s.e*k) by rw [pow_add,pow_one], ← pow_add]
  apply Nat.pow_le_pow_right (by norm_num)
  unfold Active at h
  rw [mul_add] at h
  omega

lemma inactive_zero {k l : ℕ} (h : ¬s.Active k l) : s.width k l = 0 := by
  apply Nat.div_eq_of_lt
  rw [D_power,P,P,show 2*2^(s.e*k) = 2^(1+s.e*k) by rw [pow_add,pow_one], ← pow_add]
  apply Nat.pow_lt_pow_right (by norm_num)
  unfold Active at h
  rw [mul_add] at h
  omega

lemma diagonal {k : ℕ} (h : 2 ≤ k) : ¬s.Active k k := by
  unfold Active
  have he : (2*s.e+1)*k ≤ s.h*k := Nat.mul_le_mul_right _ s.room
  nlinarith

lemma first_balance {k l : ℕ} (h : s.Active k l) :
    (s.e+s.t)*l + s.e*k ≤ s.h*k + (s.e+s.t) := by
  have ha := s.room
  unfold Active at h
  have he : s.e*s.h*k + s.h*s.e*k + s.t*s.e*k ≤ s.h^2*k := by
    linarith only [Nat.mul_le_mul_right k s.moment]
  have hx : (s.h:ℤ)-s.e > 0 := by omega
  zify at h he ⊢
  apply le_of_mul_le_mul_left _ hx
  have hp : (1:ℤ) ≤ (s.h:ℤ)-s.e := by omega
  linarith only [he,mul_le_mul_of_nonneg_left h (show (0:ℤ) ≤ s.e+s.t by positivity),
    mul_le_mul_of_nonneg_right hp (show (0:ℤ) ≤ s.e+s.t by positivity)]

lemma second_balance {k l : ℕ} (hk : 1 ≤ k) (h : s.Active k l) :
    s.e*l + 7*k ≤ s.t*((k+l)*s.g) := by
  have ha := s.room
  have ht := Nat.mul_le_mul_right (k+l) s.thin
  unfold Active at h
  apply le_of_mul_le_mul_left _ (by omega : 0 < s.h)
  linarith only [ht,Nat.mul_le_mul_left s.e h,show s.e ≤ s.h by omega,
    Nat.mul_le_mul_left s.h hk, Nat.zero_le (s.h*l)]

lemma uniform_cost {k l : ℕ} (hl : l ≤ k) (h : s.Active k l) :
    6*s.width k l * s.T^k ≤ (12*2^(s.e+s.t))*s.modulus^(k-l) := by
  have he := s.first_balance h
  have hb : (s.P k*s.P l)*s.T^k ≤ (2^(s.e+s.t) * (s.D*s.T)^(k-l)) * s.D^l := by
    rw [P,P,T_power,← pow_add,← pow_add,mul_pow,T_power,D_power,D_power,← pow_add,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by norm_num)
    rw [Nat.mul_sub,Nat.mul_sub]
    have := Nat.mul_le_mul_left s.h hl
    have := Nat.mul_le_mul_left s.t hl
    rw [add_mul] at he
    omega
  have hm := Nat.pow_le_pow_left s.p_lower (k-l)
  apply le_of_mul_le_mul_right _ (pow_pos s.D_pos l)
  have ht : s.width k l * s.D^l ≤ 2*s.P k*s.P l := Nat.div_mul_le_self _ _
  linarith only [Nat.mul_le_mul_left (6*s.T^k) ht, Nat.mul_le_mul_left 12 hb,
    Nat.mul_le_mul_left (12*2^(s.e+s.t)*s.D^l) hm]

end Scheme
end Erdos749.Tagged
