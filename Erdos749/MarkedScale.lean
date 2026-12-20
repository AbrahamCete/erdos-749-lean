import Erdos749.MarkedDebt

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Cubic
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Marked

/-! The spacing between scales is fixed once the profile is fixed.
Its exponential growth dominates both the energy threshold and the
permitted quadratic-in-the-number-of-scales total hole budget. -/

variable {a : Coin} {H : Seq} {K P : ℝ} {d m i : ℕ}

def root (d i : ℕ) := 2^(d*i)
def level (d i : ℕ) := width (root d i)
def horizon (d m : ℕ) := 2^(16*d*m)

lemma power_wins (C : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (n:ℝ)^k ≤ (2:ℝ)^n := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt k
    (by norm_num : (1:ℝ) < 2)).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const (by norm_num : (0:ℝ) < 1)] with n hn
  rw [← mul_div_assoc,div_le_one (by positivity)] at hn
  exact hn

structure Spaced (K P : ℝ) (d : ℕ) : Prop where
  pos : 0 < d
  large : 20 ≤ P
  dom : K ≤ P
  wide : 2*P^9 ≤ (2:ℝ)^d
  weight : 200000*K*d ≤ P

lemma spacing (hk : 10 ≤ K) : ∃ d P, Spaced K P d := by
  obtain ⟨d,hd,h⟩ := ((eventually_gt_atTop 0).and
    (power_wins (2*(200000*K)^9) 9)).exists
  have he : (1:ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨d,200000*K*d,hd,?_,?_,?_,le_rfl⟩
  · nlinarith only [hk,he]
  · nlinarith only [hk,he]
  · rw [mul_pow (200000*K),← mul_assoc]
    exact h

lemma root_step (d i) : root d (i+1) = root d i * 2^d := by
  rw [root,root,Nat.mul_succ,pow_add]

lemma level_eq (d i) : level d i = 2^(2*(d*i)+2) := by
  rw [level,width,root,← pow_mul,pow_add,mul_comm (d*i) 2,mul_comm]
  rfl

lemma level_mono (d) : Monotone (level d) := by
  intro i j h
  rw [level_eq,level_eq]
  gcongr

lemma level_le (hd : 0 < d) (hm : 0 < m) :
    level d (3*m) ≤ 2^(8*d*m) ∧ 2^(8*d*m) ≤ horizon d m := by
  rw [level_eq,horizon]
  have hh : 1 ≤ d*m := Nat.mul_pos hd hm
  constructor <;> apply Nat.pow_le_pow_right (by decide : 0 < 2) <;> nlinarith

lemma Spec.initial (s : Spec a H K) (h : Spaced K P d) (i : ℕ) :
    budget a.p (level d i) * P^8 ≤ (root d (i+1):ℝ) := by
  have hp : 0 < P := by linarith only [h.large]
  have hc := (s.mass (root d i)).trans (mul_le_mul_of_nonneg_right h.dom
    (Nat.cast_nonneg _))
  rw [root_step,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hu : P^9 ≤ (2:ℝ)^d := by linarith only [h.wide,pow_nonneg hp.le 9]
  unfold level width
  linarith only [mul_le_mul_of_nonneg_right hc (pow_nonneg hp.le 8),
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) (root d i))]

lemma Spaced.gap (h : Spaced K P d) (i : ℕ) : level d i ≤ root d (i+1)^2 := by
  rw [level,width,root_step,mul_pow,mul_comm]
  exact Nat.mul_le_mul_left _ (by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h.pos
    nlinarith)

lemma Spec.final (s : Spec a H K) (h : Spaced K P d) (hm : 0 < m)
    (hh : budget H (horizon d m) ≤ (m:ℝ)^2) :
    en (level d (3*m)) a.p ≤ P*m/2 := by
  have hx : budget H (2^(2*(8*d*m))) ≤ (((8*d*m:ℕ):ℝ))^2 := by
    rw [show 2*(8*d*m) = 16*d*m by ring]
    refine hh.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    exact_mod_cast Nat.le_mul_of_pos_left m (by have := h.pos; omega : 0 < 8*d)
  refine (en_mono (level_le h.pos hm).1 _).trans ((s.log_energy _ hx).trans ?_)
  push_cast
  have hd : (1:ℝ) ≤ d := by exact_mod_cast h.pos
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hk : 0 ≤ K := by linarith only [s.size]
  have hn : K ≤ K*d*m :=
    (le_mul_of_one_le_right hk hd).trans
      (le_mul_of_one_le_right (by positivity) hm')
  linarith only [mul_le_mul_of_nonneg_right h.weight (Nat.cast_nonneg (α := ℝ) m),hn,hk]

end Erdos749.Moment.Marked
