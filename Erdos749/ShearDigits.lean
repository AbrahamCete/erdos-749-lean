import Erdos749.ShearScale

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Shear

/-! The leading digits of a real logarithm, kept in reverse significance. -/

def tag (p : ℕ) := ⌊log p⌋₊
def frac (p : ℕ) := log p - tag p
def early (k p : ℕ) := ⌊res k * frac p⌋₊
def x (i p : ℕ) := early (i+1) p % radix i

lemma frac_pos (p) : 0 ≤ frac p := sub_nonneg.mpr (Nat.floor_le (log_natCast_nonneg _))
lemma frac_lt (p) : frac p < 1 := by
  unfold frac tag
  linarith [Nat.lt_floor_add_one (log p)]

lemma early_lower (k p) : (early k p:ℝ) ≤ res k * frac p :=
  Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (frac_pos p))

lemma early_upper (k p) : (res k:ℝ) * frac p < early k p + 1 := Nat.lt_floor_add_one _

lemma early_zero (p) : early 0 p = 0 := by
  have he := early_lower 0 p
  norm_num [res] at he
  exact Nat.lt_one_iff.mp (by exact_mod_cast he.trans_lt (frac_lt p))

lemma x_lt (i p) : x i p < radix i := Nat.mod_lt _ (radix_pos _)

lemma early_step (i p) : early (i+1) p = x i p + radix i * early i p := by
  have he : early (i+1) p / radix i = early i p := by
    unfold early
    rw [← Nat.floor_div_natCast, res_step, Nat.cast_mul]
    have hn : (radix i:ℝ) ≠ 0 := by exact_mod_cast (radix_pos _).ne'
    congr 1
    field_simp
  rw [← he,x,Nat.mod_add_div]

lemma early_of_eq {k p q : ℕ} (h : ∀ i < k, x i p = x i q) : early k p = early k q := by
  induction k with
  | zero => simp [early_zero]
  | succ k ih => rw [early_step,early_step,h k (by omega),ih (fun i hi => h i (by omega))]

def aligned (l p q u v : ℕ) := ∀ i < l, x i p + x i q = x i u + x i v

lemma aligned.symm {l p q u v} (h : aligned l p q u v) : aligned l u v p q :=
  fun i hi => (h i hi).symm

lemma early_pair {l p q u v : ℕ} (h : aligned l p q u v) :
    early l p + early l q = early l u + early l v := by
  induction l with
  | zero => simp [early_zero]
  | succ l ih =>
    rw [early_step,early_step,early_step,early_step]
    have he := ih fun i hi => h i (by omega)
    linarith only [h l (by omega),congrArg (radix l * ·) he]

lemma log_rule {a b m r : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : (r:ℝ)*(log a - log b) < m) :
    a*r < b*r + a*m := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hh := Real.log_le_sub_one_of_pos (div_pos hb' ha')
  rw [Real.log_div hb'.ne' ha'.ne',le_sub_iff_add_le,le_div_iff₀ ha'] at hh
  have he : (a:ℝ)*r < (b:ℝ)*r + (a:ℝ)*m := by
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) r),
      mul_lt_mul_of_pos_left h ha']
  exact_mod_cast he

lemma early_lt {k p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (ht : tag p = tag q) (he : early k p = early k q) :
    p * res k < q * res k + p := by
  have hl : (res k:ℝ) * (log p - log q) < (↑(1:ℕ):ℝ) := by
    have hu := early_upper k p
    have hv := early_lower k q
    unfold frac at hu hv
    rw [ht,he] at hu
    push_cast
    linarith
  simpa using log_rule hp hq hl

lemma digits_inj {k p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hp' : p < res k) (hq' : q < res k) (ht : tag p = tag q)
    (h : ∀ i < k, x i p = x i q) : p = q := by
  have he := early_of_eq h
  rcases lt_trichotomy p q with hh|hh|hh
  · have := Nat.mul_le_mul_right (res k) hh
    rw [Nat.succ_mul] at this
    have := early_lt hq hp ht.symm he.symm
    omega
  · exact hh
  · have := Nat.mul_le_mul_right (res k) hh
    rw [Nat.succ_mul] at this
    have := early_lt hp hq ht he
    omega

def width (k l : ℕ) := 2*roof k*roof l / res l

lemma product_close {k l p q u v : ℕ} (ha : aligned l p q u v)
    (hp : 0 < p) (hq : 0 < q) (hu : 0 < u) (hv : 0 < v)
    (hp' : p ≤ roof k) (hq' : q ≤ roof l) (ht : tag p = tag u) (hs : tag q = tag v) :
    p*q ≤ u*v + width k l := by
  have he : (res l:ℝ) * (log (↑(p*q):ℝ) - log (↑(u*v):ℝ)) < (↑(2:ℕ):ℝ) := by
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
    have hh : (early l p:ℝ) + early l q = early l u + early l v := by exact_mod_cast early_pair ha
    have h₁ := early_upper l p
    have h₂ := early_upper l q
    have h₃ := early_lower l u
    have h₄ := early_lower l v
    unfold frac at h₁ h₂ h₃ h₄
    rw [ht] at h₁
    rw [hs] at h₂
    linarith
  have hm := log_rule (Nat.mul_pos hp hq) (Nat.mul_pos hu hv) he
  have hx : p*q*2 ≤ 2*roof k*roof l := by
    rw [mul_comm _ 2,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hp' hq')
  rw [add_comm,← Nat.sub_le_iff_le_add,width,Nat.le_div_iff_mul_le (res_pos _),Nat.sub_mul]
  omega

end Erdos749.Shear
