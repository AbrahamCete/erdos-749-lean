import Erdos749.FiniteTable

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Packed

/-!
Certificate arithmetic in base 8192. Coefficients in a pair convolution
of a ≤4096-point set fit in twelve bits plus one comparison bit.
A single mask operation tests every coefficient below a cutoff.
-/

def digits (M : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range M, f i * 8192^i

def ones (M : ℕ) := ((1 <<< (13*M)) - 1) / 8191

lemma shift (i : ℕ) : 1 <<< (13*i) = (8192:ℕ)^i := by
  rw [Nat.shiftLeft_eq, one_mul, pow_mul]
  rfl

lemma ones_eq (M : ℕ) : ones M = ∑ i ∈ range M, (8192:ℕ)^i := by
  rw [ones,shift,Nat.geomSum_eq (by decide : 2 ≤ 8192)]

lemma flat (M a : ℕ) : a * ones M = digits M (fun _ => a) := by
  rw [ones_eq, mul_sum]; rfl

lemma digits_add (M : ℕ) (f g : ℕ → ℕ) :
    digits M f + digits M g = digits M (fun i => f i + g i) := by
  simp only [digits, add_mul, sum_add_distrib]

lemma digits_succ (M : ℕ) (f : ℕ → ℕ) :
    digits (M+1) f = f 0 + 8192 * digits M (fun i => f (i+1)) := by
  rw [digits, sum_range_succ', add_comm, digits, mul_sum, pow_zero, mul_one]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ]; ring

lemma extract {M n : ℕ} {f : ℕ → ℕ} (h : ∀ i < M, f i < 8192) (hn : n < M) :
    digits M f / 8192^n % 8192 = f n := by
  induction n generalizing M f with
  | zero =>
    cases M with
    | zero => omega
    | succ M =>
      rw [digits_succ, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (h 0 hn)]
  | succ n ih =>
    cases M with
    | zero => omega
    | succ M =>
      rw [digits_succ, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide : 0 < 8192),
        Nat.div_eq_of_lt (h 0 (by omega)), zero_add]
      exact ih (fun i hi => h (i+1) (by omega)) (by omega)

lemma compare_bit {M n : ℕ} {f : ℕ → ℕ} (h : ∀ i < M, f i < 8192) (hn : n < M) :
    (digits M f).testBit (12 + 13*n) = true ↔ 4096 ≤ f n := by
  rw [← Nat.testBit_div_two_pow, pow_mul]
  have e := Nat.testBit_mod_two_pow (digits M f / 8192^n) 13 12
  change (digits M f / 8192^n % 8192).testBit 12 =
    (digits M f / 8192^n).testBit 12 at e
  change (digits M f / 8192^n).testBit 12 = _ ↔ _
  rw [← e, extract h hn, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  have := h n hn
  norm_num
  omega

def mask (N : ℕ) := 4096 * ones N

lemma lit {n N : ℕ} (hn : n < N) : (mask N).testBit (12 + 13*n) = true := by
  rw [mask, flat, compare_bit (fun _ _ => by decide) hn]

lemma dark {M N n : ℕ} {f : ℕ → ℕ} (h : ∀ i < M, f i < 8192)
    (hN : N ≤ M) (hc : digits M f &&& mask N = 0) (hn : n < N) :
    f n < 4096 := by
  by_contra! hle
  have he := (compare_bit h (hn.trans_le hN)).mpr hle
  have hb := congrArg (fun x : ℕ => x.testBit (12 + 13*n)) hc
  simp [Nat.testBit_and, lit hn, he] at hb

lemma light {M N n : ℕ} {f : ℕ → ℕ} (h : ∀ i < M, f i < 8192)
    (hN : N ≤ M) (hc : digits M f &&& mask N = mask N) (hn : n < N) :
    4096 ≤ f n := by
  apply (compare_bit h (hn.trans_le hN)).mp
  have hb := congrArg (fun x : ℕ => x.testBit (12 + 13*n)) hc
  simpa [Nat.testBit_and, lit hn] using hb

end Erdos749.Packed
