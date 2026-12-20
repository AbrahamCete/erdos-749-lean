import Erdos749.PackedComplete

open Finset Real Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Packed
open scoped Classical Topology
noncomputable section
namespace Erdos749.Wide

/-! A variable-width version of the packed comparison. Here lanes must
also accommodate the numerator and denominator times prefix counts. -/

variable {w M n k : ℕ} {f : ℕ → ℕ}

def lane (w : ℕ) := 2^(w+1)
def pack (w M : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range M, f i * lane w ^ i
def spread (w M : ℕ) := ((1 <<< ((w+1)*M)) - 1) / (lane w - 1)
def top (w M : ℕ) := 2^w * spread w M

lemma shift (w i : ℕ) : 1 <<< ((w+1)*i) = lane w ^ i := by
  rw [Nat.shiftLeft_eq, one_mul, pow_mul]; rfl

lemma two (w : ℕ) : 2 ≤ lane w := by
  rw [lane,pow_succ]
  have : 0 < (2:ℕ)^w := by positivity
  omega

lemma spread_eq (w M : ℕ) : spread w M = ∑ i ∈ range M, lane w^i := by
  rw [spread,shift,Nat.geomSum_eq (two w)]

lemma flat (w M a : ℕ) : a * spread w M = pack w M (fun _ => a) := by
  rw [spread_eq, mul_sum]; rfl

lemma add (w M : ℕ) (f g : ℕ → ℕ) :
    pack w M f + pack w M g = pack w M (fun i => f i + g i) := by
  simp only [pack, add_mul, sum_add_distrib]

lemma sub {g : ℕ → ℕ} (h : ∀ i < M, g i ≤ f i) :
    pack w M f - pack w M g = pack w M (fun i => f i - g i) := by
  symm
  apply Nat.eq_sub_of_add_eq
  rw [add]
  exact sum_congr rfl fun i hi => by simp only [Nat.sub_add_cancel (h i (mem_range.mp hi))]

lemma scale (a w M : ℕ) (f : ℕ → ℕ) :
    a * pack w M f = pack w M (fun i => a * f i) := by
  simp only [pack, mul_sum, mul_assoc]

lemma succ (w M : ℕ) (f : ℕ → ℕ) :
    pack w (M+1) f = f 0 + lane w * pack w M (fun i => f (i+1)) := by
  rw [pack, sum_range_succ', add_comm, pack, mul_sum, pow_zero, mul_one]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ]; ring

lemma extract (h : ∀ i < M, f i < lane w) (hn : n < M) :
    pack w M f / lane w^n % lane w = f n := by
  induction n generalizing M f with
  | zero =>
    cases M with
    | zero => omega
    | succ M =>
      rw [succ, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h 0 hn)]
  | succ n ih =>
    cases M with
    | zero => omega
    | succ M =>
      rw [succ, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by have := two w; omega : 0 < lane w),
        Nat.div_eq_of_lt (h 0 (by omega)), zero_add]
      exact ih (fun i hi => h (i+1) (by omega)) (by omega)

lemma fit (h : ∀ i < M, f i < lane w) : pack w M f < lane w ^ M := by
  induction M generalizing f with
  | zero => simp [pack]
  | succ M ih =>
    rw [succ,pow_succ']
    calc
      _ < lane w + lane w * pack w M (fun i => f (i+1)) :=
        Nat.add_lt_add_right (h 0 (by omega)) _
      _ = lane w * (pack w M (fun i => f (i+1)) + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (ih (f := fun i => f (i+1)) (fun i hi => h _ (by omega)))

lemma bit (h : ∀ i < M, f i < lane w) (hn : n < M) (hk : k ≤ w) :
    (pack w M f).testBit (k + (w+1)*n) = (f n).testBit k := by
  rw [← Nat.testBit_div_two_pow, pow_mul]
  have e := Nat.testBit_mod_two_pow (pack w M f / lane w^n) (w+1) k
  rw [decide_eq_true (by omega : k < w+1), Bool.true_and] at e
  exact e.symm.trans (congrArg (fun x => Nat.testBit x k) (extract h hn))

lemma over (h : ∀ i < M, f i < lane w) (hn : M ≤ n) (k : ℕ) :
    (pack w M f).testBit (k + (w+1)*n) = false := by
  apply Nat.testBit_lt_two_pow
  have he := fit h
  rw [lane, ← pow_mul] at he
  exact he.trans_le (Nat.pow_le_pow_right (by decide)
    ((Nat.mul_le_mul_left _ hn).trans (Nat.le_add_left _ _)))

lemma compare (h : ∀ i < M, f i < lane w) (hn : n < M) :
    (pack w M f).testBit (w + (w+1)*n) = true ↔ 2^w ≤ f n := by
  rw [bit h hn le_rfl, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  have hf := h n hn
  rw [lane,pow_succ] at hf
  have hd : f n / 2^w < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
  rw [Nat.mod_eq_of_lt hd]
  calc
    _ ↔ 1 ≤ f n / 2^w := by omega
    _ ↔ _ := by rw [Nat.le_div_iff_mul_le (by positivity),one_mul]

lemma small (w : ℕ) : 2^w < lane w := by
  rw [lane,pow_succ]
  have : 0 < (2:ℕ)^w := by positivity
  omega

lemma light {N : ℕ} (h : ∀ i < M, f i < lane w)
    (hN : N ≤ M) (hc : pack w M f &&& top w N = top w N) (hn : n < N) :
    2^w ≤ f n := by
  apply (compare h (hn.trans_le hN)).mp
  have hb := congrArg (fun x : ℕ => x.testBit (w + (w+1)*n)) hc
  have hu : (top w N).testBit (w + (w+1)*n) = true := by
    rw [top, flat, compare (fun _ _ => small w) hn]
  simpa [Nat.testBit_and,hu] using hb

end Erdos749.Wide
