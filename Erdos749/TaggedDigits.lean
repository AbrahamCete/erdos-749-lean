import Erdos749.TaggedScale

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Tagged.Scheme

open Erdos749.Shear (frac tag frac_pos frac_lt log_rule)
variable (s : Scheme)

def early (k p : ℕ) := ⌊↑(s.D^k) * frac p⌋₊
def x (i p : ℕ) := s.early (i+1) p % s.D

lemma early_lower (k p) : (s.early k p:ℝ) ≤ ↑(s.D^k) * frac p :=
  Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (frac_pos p))

lemma early_upper (k p) : (↑(s.D^k):ℝ) * frac p < s.early k p + 1 := Nat.lt_floor_add_one _

lemma early_zero (p) : s.early 0 p = 0 := by
  have he := s.early_lower 0 p
  norm_num at he
  exact Nat.lt_one_iff.mp (by exact_mod_cast he.trans_lt (frac_lt p))

lemma x_lt (i p) : s.x i p < s.D := Nat.mod_lt _ s.D_pos

lemma early_step (i p) : s.early (i+1) p = s.x i p + s.D * s.early i p := by
  have he : s.early (i+1) p / s.D = s.early i p := by
    unfold early
    rw [← Nat.floor_div_natCast, pow_succ, Nat.cast_mul]
    have hn : (s.D:ℝ) ≠ 0 := by exact_mod_cast s.D_pos.ne'
    congr 1
    field_simp
  rw [← he,x,Nat.mod_add_div]

lemma early_of_eq {k p q : ℕ} (h : ∀ i < k, s.x i p = s.x i q) : s.early k p = s.early k q := by
  induction k with
  | zero => simp [s.early_zero]
  | succ k ih => rw [s.early_step,s.early_step,h k (by omega),ih (fun i hi => h i (by omega))]

def aligned (l p q u v : ℕ) := ∀ i < l, s.x i p + s.x i q = s.x i u + s.x i v

lemma aligned.flip {l p q u v} (h : s.aligned l p q u v) : s.aligned l u v p q :=
  fun i hi => (h i hi).symm

lemma early_pair {l p q u v : ℕ} (h : s.aligned l p q u v) :
    s.early l p + s.early l q = s.early l u + s.early l v := by
  induction l with
  | zero => simp [s.early_zero]
  | succ l ih =>
    rw [s.early_step,s.early_step,s.early_step,s.early_step]
    have he := ih fun i hi => h i (by omega)
    linarith only [h l (by omega),congrArg (s.D * ·) he]

lemma early_lt {k p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (ht : tag p = tag q) (he : s.early k p = s.early k q) :
    p * s.D^k < q * s.D^k + p := by
  have hl : (↑(s.D^k):ℝ) * (log p - log q) < (↑(1:ℕ):ℝ) := by
    have hu := s.early_upper k p
    have hv := s.early_lower k q
    unfold frac at hu hv
    rw [ht,he] at hu
    push_cast at hu hv ⊢
    linarith
  simpa using log_rule hp hq hl

lemma digits_inj {k p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hp' : p < s.D^k) (hq' : q < s.D^k) (ht : tag p = tag q)
    (h : ∀ i < k, s.x i p = s.x i q) : p = q := by
  have he := s.early_of_eq h
  rcases lt_trichotomy p q with hh|hh|hh
  · have := Nat.mul_le_mul_right (s.D^k) hh
    rw [Nat.succ_mul] at this
    have := s.early_lt hq hp ht.symm he.symm
    omega
  · exact hh
  · have := Nat.mul_le_mul_right (s.D^k) hh
    rw [Nat.succ_mul] at this
    have := s.early_lt hp hq ht he
    omega

lemma product_close {k l p q u v : ℕ} (ha : s.aligned l p q u v)
    (hp : 0 < p) (hq : 0 < q) (hu : 0 < u) (hv : 0 < v)
    (hp' : p ≤ s.P k) (hq' : q ≤ s.P l) (ht : tag p = tag u) (hs : tag q = tag v) :
    p*q ≤ u*v + s.width k l := by
  have he : (↑(s.D^l):ℝ) * (log (↑(p*q):ℝ) - log (↑(u*v):ℝ)) < (↑(2:ℕ):ℝ) := by
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
    have hh : (s.early l p:ℝ) + s.early l q = s.early l u + s.early l v := by exact_mod_cast s.early_pair ha
    have h₁ := s.early_upper l p
    have h₂ := s.early_upper l q
    have h₃ := s.early_lower l u
    have h₄ := s.early_lower l v
    unfold frac at h₁ h₂ h₃ h₄
    rw [ht] at h₁
    rw [hs] at h₂
    push_cast at h₁ h₂ h₃ h₄
    linarith
  have hm := log_rule (Nat.mul_pos hp hq) (Nat.mul_pos hu hv) he
  have hx : p*q*2 ≤ 2*s.P k*s.P l := by
    rw [mul_comm _ 2,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hp' hq')
  rw [add_comm,← Nat.sub_le_iff_le_add,width,Nat.le_div_iff_mul_le (pow_pos s.D_pos _),Nat.sub_mul]
  omega

end Erdos749.Tagged.Scheme
