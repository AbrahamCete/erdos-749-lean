import Erdos749.CascadeInstall

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade

/-! Encode zero-, one- and two-summand columns in disjoint intervals.
The same integer radixFor is used at all levels and all lengths. -/

variable {n k l K L : ℕ} {R : Row (ambient n)} {a b c d : Word}

def digit (R : Row (ambient n)) (k : ℕ) (u : Word) (i : ℕ) :=
  if i < k then ambient n + (shear R u i).val else 0
def pack (n : ℕ) (f : Word) (k : ℕ) := ∑ i ∈ range k, f i * radixFor n ^ i
def number (R : Row (ambient n)) (k : ℕ) (u : Word) := pack n (digit R k u) k

lemma digit_bound (R : Row (ambient n)) (k u i) : digit R k u i < 2*ambient n := by
  have := (shear R u i).val_lt
  unfold digit; split <;> omega

lemma sum_digit_bound (R : Row (ambient n)) (k l a b i) :
    digit R k a i + digit R l b i < radixFor n := by
  have := digit_bound R k a i
  have := digit_bound R l b i
  have := (ambient_bounds n).2.2
  omega

lemma pack_step (n) (f : Word) (k) :
    pack n f (k+1) = pack n f k + f k * radixFor n^k := sum_range_succ _ _

lemma pack_lt {f : Word} (h : ∀ i, f i < radixFor n) (k) : pack n f k < radixFor n^k := by
  induction k with
  | zero => norm_num [pack]
  | succ k ih =>
    rw [pack_step,pow_succ]
    have he := Nat.mul_le_mul_right (radixFor n^k) (h k)
    rw [Nat.succ_mul, mul_comm (radixFor n)] at he
    omega

lemma pack_inj {f g : Word} (hf : ∀ i, f i < radixFor n) (hg : ∀ i, g i < radixFor n)
    (he : pack n f k = pack n g k) : ∀ i < k, f i = g i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have last (F : Word) (h : ∀ i, F i < radixFor n) :
        pack n F (k+1) / radixFor n^k = F k := by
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

lemma number_lt (R : Row (ambient n)) (k a) : number R k a < radixFor n^k :=
  pack_lt (fun i => by have := digit_bound R k a i; have := (ambient_bounds n).2.2; omega) k

lemma longer (R : Row (ambient n)) (a k N) (h : k ≤ N) : pack n (digit R k a) N = number R k a := by
  induction N,h using Nat.le_induction with
  | base => rfl
  | succ N h ih =>
    rw [pack_step,ih,show digit R k a N = 0 by simp [digit,not_lt.mpr h]]
    simp

lemma code_pair (R : Row (ambient n)) (a b k l N) (h : k ≤ N) (h' : l ≤ N) :
    pack n (fun i => digit R k a i + digit R l b i) N = number R k a + number R l b := by
  rw [← longer R a k N h,← longer R b l N h']
  simp only [pack,add_mul,sum_add_distrib]

lemma sum_digits (he : number R k a + number R l b = number R K c + number R L d) (i) :
    digit R k a i + digit R l b i = digit R K c i + digit R L d i := by
  let N := k+l+K+L+i+1
  apply pack_inj (sum_digit_bound R k l a b) (sum_digit_bound R K L c d)
    (k := N) _ i (by unfold N; omega)
  rw [code_pair _ _ _ _ _ _ (by unfold N; omega) (by unfold N; omega),
    code_pair _ _ _ _ _ _ (by unfold N; omega) (by unfold N; omega),he]

lemma lengths (hl : l ≤ k) (hL : L ≤ K)
    (he : number R k a + number R l b = number R K c + number R L d) : k = K ∧ l = L := by
  have hh (i : ℕ) : (i < k ↔ i < K) ∧ (i < l ↔ i < L) := by
    have ht := sum_digits he i
    have := (shear R a i).val_lt
    have := (shear R b i).val_lt
    have := (shear R c i).val_lt
    have := (shear R d i).val_lt
    unfold digit at ht
    split_ifs at ht <;> omega
  have := hh k
  have := hh K
  have := hh l
  have := hh L
  omega

lemma recover (hl : l ≤ k) {x y : Link}
    (hx : Short k (2^n) x.1 ∧ Short l (2^n) x.2)
    (hy : Short k (2^n) y.1 ∧ Short l (2^n) y.2)
    (he : number R k x.1 + number R l x.2 = number R k y.1 + number R l y.2) :
    Same R k l x y := by
  have hp := (ambient_bounds n).2.1
  constructor
  · intro i hi
    have hh (i) (hi : i < l) : shear R (x.1+x.2) i = shear R (y.1+y.2) i := by
      have ht := sum_digits he i
      simp only [digit,hi,hi.trans_le hl,↓reduceIte] at ht
      have hu : (shear R x.1 i).val+(shear R x.2 i).val =
          (shear R y.1 i).val+(shear R y.2 i).val := by omega
      rw [shear_add,shear_add]
      simpa only [Nat.cast_add,ZMod.natCast_zmod_val] using
        congrArg (fun z : ℕ => (z:ZMod (ambient n))) hu
    induction i using Nat.strong_induction_on with
    | h i ih =>
      specialize hh i hi
      have hsum : ∑ j ∈ range i, R i j * ((x.1+x.2) j : ZMod (ambient n)) =
          ∑ j ∈ range i, R i j * ((y.1+y.2) j : ZMod (ambient n)) := by
        apply sum_congr rfl
        intro j hj
        have hji := mem_range.mp hj
        simp only [Pi.add_apply,ih j hji (hji.trans hi)]
      rw [shear,shear,hsum] at hh
      have := hx.1.1 i (hi.trans_le hl)
      have := hx.2.1 i hi
      have := hy.1.1 i (hi.trans_le hl)
      have := hy.2.1 i hi
      exact cast_inj (by omega) (by omega) (add_right_cancel hh)
  · intro i h₁ h₂
    have ht := sum_digits he i
    simp only [digit,h₂,not_lt.mpr h₁,↓reduceIte] at ht
    exact ZMod.val_injective _ (by omega)

end Erdos749.Cascade
