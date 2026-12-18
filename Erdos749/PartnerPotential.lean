import Erdos749.PartnerIncidence

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Partner

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {g p l t z y x L K : ℕ} {I : Finset ℕ} {P : Finset Pair}

/-! The truncated binomial weight is (1+z)^m - 1 - mz.
Using a recurrence keeps all the calculations in the natural numbers.
Its first increment is zero, so it can be summed over unbounded hosts. -/

def weight (z : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => weight z m + z*(weight z m + z*m)

lemma binomial (z m : ℕ) : (1+z)^m = 1+z*m+weight z m := by
  induction m with
  | zero => simp [weight]
  | succ m ih => rw [pow_succ,ih,weight]; ring

lemma payment (z m : ℕ) (hm : 0 < m) : z^m ≤ weight z m + z*m := by
  have hh (n : ℕ) : 1+z^(n+1) ≤ (1+z)^(n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ z (n+1),pow_succ (1+z) (n+1)]
      exact le_trans (by nlinarith only [Nat.zero_le (z^(n+1)),Nat.zero_le z])
        (Nat.mul_le_mul_right (1+z) ih)
  cases m with
  | zero => omega
  | succ m =>
    have h := hh m
    rw [binomial] at h
    omega

lemma scale (z m : ℕ) : weight (2*z) m ≤ 2^m * weight z m := by
  induction m with
  | zero => simp [weight]
  | succ m ih =>
    rw [weight,weight.eq_2 z,pow_succ]
    cases m with
    | zero => simp [weight]
    | succ m =>
      have hh : 2 ≤ 2^(m+1) := Nat.le_self_pow (by omega) _
      nlinarith only [ih,Nat.mul_le_mul_left z ih,
        Nat.mul_le_mul_right (z*z*(m+1)) hh,Nat.zero_le (2^(m+1)*weight z (m+1))]

def wealth (D : Set ℕ) (F : Finset ℕ) (z n : ℕ) := weight z (level D F n)

def fee (D : Set ℕ) (F : Finset ℕ) (z x n : ℕ) :=
  z * marked D x (wealth D F z) n + z^2 * marked D x (level D F) n

lemma level_insert (hx : x ∉ F) (D : Set ℕ) (n : ℕ) :
    level D (insert x F) n = level D F n + if matchesAt D n x then 1 else 0 := by
  unfold level
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (fun h => hx (mem_filter.mp h).1)]
  · rfl

lemma wealth_insert (hx : x ∉ F) (D : Set ℕ) (z n : ℕ) :
    wealth D (insert x F) z n = wealth D F z n + fee D F z x n := by
  unfold fee marked wealth
  rw [level_insert hx]
  split
  · rw [weight]
    ring
  · simp

lemma level_cap (hx : x ∉ F) (hk : 0 < k) (hm : level D F n ≤ k)
    (hf : fee D F z x n < z^(k+1)) : level D (insert x F) n ≤ k := by
  rw [level_insert hx]
  split
  next h =>
    by_contra! hh
    have he : level D F n = k := by omega
    unfold fee marked wealth at hf
    rw [ite_eq_left h,ite_eq_left h,he] at hf
    exact hf.not_ge (by rw [pow_succ]; nlinarith only [Nat.mul_le_mul_left z (payment z k hk)])
  next => omega

end Erdos749.Trap.Partner
