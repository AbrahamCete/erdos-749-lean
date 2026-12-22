import Erdos749.FjordHistory

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology BigOperators
noncomputable section
namespace Erdos749.Fjord
open Trellis Harbor Packets
open Page (Covers)

variable {a b c d e h i j k l m n p q r s t u v w x y z C D K L M N R T W : ℕ}

/-! One exponential-moment test, with a tilt paid for by a dyadic denominator. -/

def pot (a : ℕ) := 2^(a+8)

def toll (a j : ℕ) := (a+1)/(j+1)+1

lemma pot_large (a : ℕ) : 9 ≤ pot a :=
  le_trans (by decide : 9 ≤ 2^8) (Nat.pow_le_pow_right (by decide) (by omega))

lemma pot_card (a : ℕ) : (a+1)*4^a*(72*4^a) ≤ (pot a)^20001 := by
  calc
    _ ≤ 2^a*4^a*(2^8*4^a) := Nat.mul_le_mul (Nat.mul_le_mul_right _
      (Nat.lt_two_pow_self (n:=a))) (Nat.mul_le_mul_right _ (by decide))
    _ ≤ _ := by
      rw [show (4:ℕ)=2^2 by rfl,← pow_mul,← pow_add,← pow_add,← pow_add,pot,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

lemma toll_pos (a j : ℕ) : 1 ≤ toll a j := Nat.succ_pos _

lemma toll_top (a j : ℕ) : toll a j ≤ a+2 :=
  Nat.succ_le_succ (Nat.div_le_self _ _)

lemma toll_covers (a j : ℕ) : a+1 ≤ toll a j * (j+1) :=
  ((Nat.div_lt_iff_lt_mul (by omega : 0 < j+1)).mp (Nat.lt_succ_self _)).le

lemma toll_end (a : ℕ) : toll a (a/5000) ≤ 5001 := by
  unfold toll
  suffices (a+1)/(a/5000+1) < 5001 by omega
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  omega

lemma toll_width (a v : ℕ) : toll a (width (band v)) ≤ 5*toll a v := by
  have hh := (toll_covers a v).trans (Nat.mul_le_mul_left _ (width_pays v))
  rw [← mul_assoc,mul_comm (toll a v)] at hh
  rw [mul_comm] at hh
  have := Nat.div_le_of_le_mul hh
  have := toll_pos a v
  unfold toll at *
  omega

lemma toll_mono (h : a ≤ m) (j : ℕ) : toll a j ≤ toll m j :=
  Nat.succ_le_succ (Nat.div_le_div_right (Nat.succ_le_succ h))

lemma gate {b u : ℝ} (hb : b ≤ K) (hm : 2^j*u ≤ (K:ℝ)*(a+1)) :
    Gate (pot a) b u (↑(400000*K*toll a j : ℕ)) := by
  have h₀ : (1:ℝ)/2 ≤ log 2 := by linarith [log_two_gt_d9]
  have h₁ : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  have h₂ : (a:ℝ)+1 ≤ (toll a j:ℝ)*(j+1) := by exact_mod_cast toll_covers a j
  have h₃ : log (pot a) ≤ 8*((a:ℝ)+1) := by
    simp only [pot,Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_add]
    nlinarith
  have h₄ : 0 ≤ log (pot a) := log_nonneg (by exact_mod_cast
    (le_trans (by decide : 1 ≤ 9) (pot_large a)))
  have ht : 0 < (j+1:ℝ)*log 2 := mul_pos (by positivity) (by linarith)
  refine ⟨(j+1:ℝ)*log 2,ht,?_⟩
  have he : exp (((j:ℝ)+1)*log 2) = 2^j*2 := by
    rw [add_mul,one_mul,exp_add,exp_nat_mul,exp_log (by norm_num)]
  rw [he]
  have hg : (2^j*2-1)*u ≤ 2*((K:ℝ)*(a+1)) := by
    by_cases hu : 0 ≤ u
    · linarith
    have hh : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
    exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_le.mp hu).le).trans (by positivity)
  have hx := (mul_le_mul_of_nonneg_right hb h₄).trans (mul_le_mul_of_nonneg_left h₃
    (Nat.cast_nonneg K))
  have hy := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg K)
  have hz := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ (K:ℝ)*(toll a j)*((j:ℝ)+1)
    by positivity)
  push_cast
  linarith only [hg,hx,hy,hz,show 0 ≤ (K:ℝ)*((a:ℝ)+1) by positivity]

end Erdos749.Fjord
