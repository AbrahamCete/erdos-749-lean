import Erdos749.TaggedTable

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Tagged.Scheme

/-! The activity marker lets every integer sum recover its two shell
indices as well as the low raw and high sheared equalities. -/

variable (s : Scheme) {k l K L : ℕ}

def digit (w : s.Table) (a : s.Point k) (i : ℕ) :=
  if i < k then s.modulus + (s.Y w i a).val else 0
def pack (f : ℕ → ℕ) (k : ℕ) := ∑ i ∈ range k, f i * s.B^i
def code (w : s.Table) (a : s.Point k) := s.pack (s.digit w a) k

lemma digit_bound (w : s.Table) (a : s.Point k) (i : ℕ) : s.digit w a i < 2*s.modulus := by
  have := (s.Y w i a).val_lt
  unfold digit
  split <;> omega

lemma sum_digit_bound (w : s.Table) (a : s.Point k) (b : s.Point l) (i : ℕ) :
    s.digit w a i + s.digit w b i < s.B := by
  have := s.digit_bound w a i
  have := s.digit_bound w b i
  have := s.p_upper
  omega

lemma pack_step (f : ℕ → ℕ) (k) : s.pack f (k+1) = s.pack f k + f k * s.B^k := by
  rw [pack,pack,sum_range_succ]

lemma pack_lt {f : ℕ → ℕ} (h : ∀ i, f i < s.B) (k) : s.pack f k < s.B^k := by
  induction k with
  | zero => norm_num [pack]
  | succ k ih =>
    rw [s.pack_step,pow_succ]
    have he := Nat.mul_le_mul_right (s.B^k) (h k)
    rw [Nat.succ_mul, mul_comm s.B] at he
    omega

lemma pack_inj {f g : ℕ → ℕ} (hf : ∀ i, f i < s.B) (hg : ∀ i, g i < s.B)
    (he : s.pack f k = s.pack g k) : ∀ i < k, f i = g i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have last (F : ℕ → ℕ) (h : ∀ i, F i < s.B) :
        s.pack F (k+1) / s.B^k = F k := by
      rw [s.pack_step]
      apply Nat.div_eq_of_lt_le (Nat.le_add_left _ _)
      rw [Nat.succ_mul]
      have := s.pack_lt h k
      omega
    have hh : f k = g k := by rw [← last f hf,← last g hg,he]
    rw [s.pack_step,s.pack_step,hh] at he
    intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
    · exact ih (Nat.add_right_cancel he) i h
    · exact hh

lemma code_lt (w : s.Table) (a : s.Point k) : s.code w a < s.B^k :=
  s.pack_lt (fun i => by have := s.digit_bound w a i; have := s.p_upper; omega) k

lemma pad (w : s.Table) (a : s.Point k) (N) (h : k ≤ N) : s.pack (s.digit w a) N = s.code w a := by
  induction N,h using Nat.le_induction with
  | base => rfl
  | succ N h ih =>
    rw [s.pack_step,ih,show s.digit w a N = 0 by simp [digit,not_lt.mpr h]]
    simp

lemma code_pair (w : s.Table) (a : s.Point k) (b : s.Point l) (N) (h : k ≤ N) (h' : l ≤ N) :
    s.pack (fun i => s.digit w a i + s.digit w b i) N = s.code w a + s.code w b := by
  rw [← s.pad w a N h,← s.pad w b N h']
  simp only [pack,add_mul,sum_add_distrib]

variable {w : s.Table} {a : s.Point k} {b : s.Point l} {c : s.Point K} {d : s.Point L}
lemma sum_digits (he : s.code w a + s.code w b = s.code w c + s.code w d) (i) :
    s.digit w a i + s.digit w b i = s.digit w c i + s.digit w d i := by
  let N := k+l+K+L+i+1
  apply s.pack_inj (s.sum_digit_bound w a b) (s.sum_digit_bound w c d)
    (k := N) _ i (by unfold N; omega)
  rw [s.code_pair _ _ _ _ (by unfold N; omega) (by unfold N; omega),
    s.code_pair _ _ _ _ (by unfold N; omega) (by unfold N; omega),he]

lemma lengths (hl : l ≤ k) (hL : L ≤ K)
    (he : s.code w a + s.code w b = s.code w c + s.code w d) : k = K ∧ l = L := by
  have hh (i : ℕ) : (i < k ↔ i < K) ∧ (i < l ↔ i < L) := by
    have ht := s.sum_digits he i
    have := (s.Y w i a).val_lt
    have := (s.Y w i b).val_lt
    have := (s.Y w i c).val_lt
    have := (s.Y w i d).val_lt
    unfold digit at ht
    split_ifs at ht <;> omega
  have := hh k
  have := hh K
  have := hh l
  have := hh L
  omega

variable {u v : s.Link k l}

lemma low_Y (hl : l ≤ k)
    (he : s.code w u.1 + s.code w u.2 = s.code w v.1 + s.code w v.2)
    (i) (hi : i < l) : s.Y w i u.1 + s.Y w i u.2 = s.Y w i v.1 + s.Y w i v.2 := by
  have hx := s.sum_digits he i
  simp only [digit,hi,hi.trans_le hl,ite_true] at hx
  have hv : (s.Y w i u.1).val + (s.Y w i u.2).val =
      (s.Y w i v.1).val + (s.Y w i v.2).val := by omega
  have hz := congrArg (Nat.cast : ℕ → s.K) hv
  simpa only [Nat.cast_add,ZMod.natCast_zmod_val] using hz

lemma low_z (hl : l ≤ k)
    (he : s.code w u.1 + s.code w u.2 = s.code w v.1 + s.code w v.2) : s.Low u v := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    exact s.Y_sum (u := u) (v := v) (w := w)
      (fun j hj => ih j hj (by omega)) (s.low_Y (u := u) (v := v) hl he i hi)

lemma high_Y (he : s.code w u.1 + s.code w u.2 = s.code w v.1 + s.code w v.2) :
    s.High w u v := by
  intro i hi
  have hx := s.sum_digits he i
  obtain ⟨hl,hk⟩ := mem_Ico.mp hi
  simp only [digit,hk,not_lt.mpr hl,ite_true,ite_false] at hx
  exact ZMod.val_injective _ (by omega)

lemma code_inj {c : s.Point k} (ha : a ∈ s.pool k) (hc : c ∈ s.pool k)
    (he : s.code w a = s.code w c) : a = c := by
  apply s.z_inj ha hc
  have h := s.low_z (u := (a,a)) (v := (c,a)) (le_refl k) (congrArg (· + s.code w a) he)
  exact fun i hi => Nat.add_right_cancel (h i hi)

end Erdos749.Tagged.Scheme
