import Erdos749.SplitRates

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Split

/-! Give each whole raw digit to just one logarithm. -/

def tick : ℕ → ℕ
  | 0 => 0
  | i+1 => tick i + if (tick i:ℝ) < h*(i:ℝ)^2 then 2*i+1 else 0

def first (i : ℕ) := (tick i:ℝ) < h*(i:ℝ)^2
def second (i : ℕ) := ¬first i

def len (on : ℕ → Prop) (i : ℕ) := if on i then 2*i+1 else 0

def clock (on : ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | i+1 => clock on i + len on i

def Tuned (on : ℕ → Prop) (s : ℝ) :=
  ∀ k : ℕ, s*(k:ℝ)^2-2*k ≤ clock on k ∧ (clock on k:ℝ) ≤ s*(k:ℝ)^2+2*k

lemma first_eq (i : ℕ) : clock first i = tick i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [clock,len,ih,tick]
    by_cases ha : first i
    · rw [ite_eq_left ha,ite_eq_left (show (tick i:ℝ) < h*(i:ℝ)^2 from ha)]
    · rw [ite_eq_right ha,ite_eq_right (show ¬(tick i:ℝ) < h*(i:ℝ)^2 from ha)]

lemma clocks (i : ℕ) : clock first i + clock second i = i^2 := by
  induction i with
  | zero => simp [clock]
  | succ i ih =>
    rw [clock,clock,len,len,second]
    by_cases h : first i <;> simp [h] <;> linarith

lemma first_tuned : Tuned first h := by
  intro i
  induction i with
  | zero => simp [clock]
  | succ i ih =>
    have hp : h*(2*(i:ℝ)+1) ≤ 2*i+1 :=
      mul_le_of_le_one_left (by positivity) primary.cap
    have hz : 0 ≤ h*(2*(i:ℝ)+1) := by
      have hh : 0 ≤ h := by linarith [h_window]
      positivity
    rw [clock,len]
    by_cases ha : first i
    · rw [ite_eq_left ha]
      rw [first,← first_eq] at ha
      push_cast
      constructor <;> linarith
    · rw [ite_eq_right ha]
      rw [first,← first_eq] at ha
      push_cast
      constructor <;> linarith

lemma second_tuned : Tuned second b := by
  intro i
  have he : (clock first i:ℝ)+clock second i = (i:ℝ)^2 := by exact_mod_cast clocks i
  have hh := first_tuned i
  unfold h at hh
  constructor <;> linarith

variable (on : ℕ → Prop)

def res (k) := 2^clock on k
def radix (i) := 2^len on i

lemma res_step (i) : res on (i+1) = radix on i * res on i := by
  rw [res,res,radix,clock,add_comm,pow_add]

lemma res_pos (k) : 0 < res on k := by unfold res; positivity
lemma radix_pos (i) : 0 < radix on i := by unfold radix; positivity

def early (k p) := ⌊res on k * Shear.frac p⌋₊
def digit (i p) := early on (i+1) p % radix on i

lemma early_lower (k p) : (early on k p:ℝ) ≤ res on k * Shear.frac p :=
  Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (Shear.frac_pos p))

lemma early_upper (k p) : (res on k:ℝ) * Shear.frac p < early on k p + 1 :=
  Nat.lt_floor_add_one _

lemma early_zero (p) : early on 0 p = 0 := by
  have he := early_lower on 0 p
  norm_num [res,clock] at he
  exact Nat.lt_one_iff.mp (by exact_mod_cast he.trans_lt (Shear.frac_lt p))

lemma digit_lt (i p) : digit on i p < radix on i := Nat.mod_lt _ (radix_pos _ _)

lemma early_step (i p) : early on (i+1) p = digit on i p + radix on i * early on i p := by
  have he : early on (i+1) p / radix on i = early on i p := by
    unfold early
    rw [← Nat.floor_div_natCast,res_step,Nat.cast_mul]
    have hn : (radix on i:ℝ) ≠ 0 := by exact_mod_cast (radix_pos _ _).ne'
    congr 1
    field_simp
  rw [← he,digit,Nat.mod_add_div]

lemma early_of_eq {k p q : ℕ} (h : ∀ i < k, digit on i p = digit on i q) :
    early on k p = early on k q := by
  induction k with
  | zero => simp [early_zero]
  | succ k ih => rw [early_step,early_step,h k (by omega),ih (fun i hi => h i (by omega))]

def aligned (l p q u v : ℕ) :=
  ∀ i < l, digit on i p + digit on i q = digit on i u + digit on i v

lemma early_pair {l p q u v : ℕ} (ha : aligned on l p q u v) :
    early on l p + early on l q = early on l u + early on l v := by
  induction l with
  | zero => simp [early_zero]
  | succ l ih =>
    rw [early_step,early_step,early_step,early_step]
    have he := ih fun i hi => ha i (by omega)
    linarith only [ha l (by omega),congrArg (radix on l * ·) he]

end Erdos749.Split
