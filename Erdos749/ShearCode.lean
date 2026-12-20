import Erdos749.ShearHash

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Shear

/-! The integer code: an activity marker and one field residue per
row. Pair sums have no carries, and recover both shell indices. -/

variable {k l K L p q u v : ℕ} {w : Table}

def digit (w : Table) (k p i : ℕ) :=
  if i < k then modulus i + (Y (w i) p).val else 0

def pack (f : ℕ → ℕ) (k : ℕ) := ∑ i ∈ range k, f i * base i

def code (w : Table) (k p : ℕ) := pack (digit w k p) k

lemma digit_bound (w k p i) : digit w k p i < 8 * radix i := by
  have := (Y (w i) p).val_lt
  have := (modulus_spec i).2.2
  unfold digit
  split <;> omega

lemma sum_digit_bound (w k p l q i) : digit w k p i + digit w l q i < 16 * radix i := by
  have := digit_bound w k p i
  have := digit_bound w l q i
  omega

lemma pack_step (f : ℕ → ℕ) (k) : pack f (k+1) = pack f k + f k * base k := by
  rw [pack,pack,sum_range_succ]

lemma pack_lt {f : ℕ → ℕ} (h : ∀ i, f i < 16 * radix i) (k) : pack f k < base k := by
  induction k with
  | zero => norm_num [pack,base]
  | succ k ih =>
    rw [pack_step,base_step]
    have he := Nat.mul_le_mul_right (base k) (h k)
    rw [Nat.succ_mul, mul_comm (16 * _)] at he
    omega

lemma pack_inj {f g : ℕ → ℕ} (hf : ∀ i, f i < 16 * radix i) (hg : ∀ i, g i < 16 * radix i)
    (he : pack f k = pack g k) : ∀ i < k, f i = g i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have last (F : ℕ → ℕ) (h : ∀ i, F i < 16 * radix i) :
        pack F (k+1) / base k = F k := by
      rw [pack_step]
      apply Nat.div_eq_of_lt_le (Nat.le_add_left _ _)
      rw [Nat.succ_mul]
      have := pack_lt h k
      omega
    have hh : f k = g k := by rw [← last f hf,← last g hg,he]
    rw [pack_step,pack_step,hh] at he
    intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
    · exact ih (Nat.add_right_cancel he) i h
    · exact hh

lemma code_lt (w k p) : code w k p < base k :=
  pack_lt (fun i => by have := digit_bound w k p i; omega) k

lemma pad (w k p N) (h : k ≤ N) : pack (digit w k p) N = code w k p := by
  induction N,h using Nat.le_induction with
  | base => rfl
  | succ N h ih =>
    rw [pack_step,ih,show digit w k p N = 0 by simp [digit,not_lt.mpr h]]
    simp

lemma code_pair (w k p l q N) (h : k ≤ N) (h' : l ≤ N) :
    pack (fun i => digit w k p i + digit w l q i) N = code w k p + code w l q := by
  rw [← pad w k p N h,← pad w l q N h']
  simp only [pack,add_mul,sum_add_distrib]

lemma sum_digits (he : code w k p + code w l q = code w K u + code w L v) (i) :
    digit w k p i + digit w l q i = digit w K u i + digit w L v i := by
  let N := k+l+K+L+i+1
  apply pack_inj (sum_digit_bound w k p l q) (sum_digit_bound w K u L v)
    (k := N) _ i (by unfold N; omega)
  rw [code_pair _ _ _ _ _ _ (by unfold N; omega) (by unfold N; omega),
    code_pair _ _ _ _ _ _ (by unfold N; omega) (by unfold N; omega),he]

lemma lengths (hl : l ≤ k) (hL : L ≤ K)
    (he : code w k p + code w l q = code w K u + code w L v) : k = K ∧ l = L := by
  have hh (i : ℕ) : (i < k ↔ i < K) ∧ (i < l ↔ i < L) := by
    have ht := sum_digits he i
    have := (Y (w i) p).val_lt
    have := (Y (w i) q).val_lt
    have := (Y (w i) u).val_lt
    have := (Y (w i) v).val_lt
    unfold digit at ht
    split_ifs at ht <;> omega
  have := hh k
  have := hh K
  have := hh l
  have := hh L
  omega

lemma low_Y (hl : l ≤ k) (he : code w k p + code w l q = code w k u + code w l v)
    (i) (hi : i < l) : Y (w i) p + Y (w i) q = Y (w i) u + Y (w i) v := by
  have hx := sum_digits he i
  simp only [digit,hi,hi.trans_le hl,ite_true] at hx
  have hv : (Y (w i) p).val + (Y (w i) q).val = (Y (w i) u).val + (Y (w i) v).val := by omega
  have hz := congrArg (Nat.cast : ℕ → ZMod (modulus i)) hv
  simpa only [Nat.cast_add,ZMod.natCast_zmod_val] using hz

lemma low_x (hl : l ≤ k) (he : code w k p + code w l q = code w k u + code w l v) :
    aligned l p q u v := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    exact Y_sum (fun j hj => ih j hj (by omega)) (low_Y hl he i hi)

lemma high_Y (he : code w k p + code w l q = code w k u + code w l v)
    (i) (hi : i ∈ Ico l k) : Y (w i) p = Y (w i) u := by
  have hx := sum_digits he i
  obtain ⟨hl,hk⟩ := mem_Ico.mp hi
  simp only [digit,hk,not_lt.mpr hl,ite_true,ite_false] at hx
  exact ZMod.val_injective _ (by omega)

lemma code_inj (hk : 256 ≤ k) (hp : p ∈ shell k) (hq : q ∈ shell k)
    (he : code w k p = code w k q) : p = q := by
  apply shell_inj hk hp hq
  have ha := low_x (l := k) (le_refl k) (congrArg (· + code w k p) he)
  intro i hi
  exact Nat.add_right_cancel (ha i hi)

end Erdos749.Shear
