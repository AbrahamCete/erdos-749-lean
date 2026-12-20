import Erdos749.OrchardInterpolation

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis

open scoped Pointwise
open Submodule Module
variable {K ι Y : Type} [Field K] [Fintype ι]
variable {w : ι → ℕ} {x : ι → Y → K} {s t : ℕ} {f g : Y → K}

def word (x : ι → Y → K) (a : ι → ℕ) : Y → K := ∏ i, x i ^ a i

def wt (w a : ι → ℕ) : ℕ := ∑ i, w i * a i

def grade (x : ι → Y → K) (w : ι → ℕ) (s : ℕ) : Submodule K (Y → K) :=
  span K {f | ∃ a, wt w a ≤ s ∧ word x a = f}

lemma grade_word (a : ι → ℕ) (h : wt w a ≤ s) : word x a ∈ grade x w s :=
  subset_span ⟨a, h, rfl⟩

lemma grade_one : (1 : Y → K) ∈ grade x w s := by
  simpa [word] using grade_word (w := w) (x := x) (s := s) 0 (by simp [wt])

lemma grade_const (c : K) : (fun _ : Y => c) ∈ grade x w s := by
  rw [show (fun _ : Y => c) = c • (1 : Y → K) by ext; simp]
  exact (grade x w s).smul_mem c grade_one

lemma mono_grade (h : s ≤ t) : grade x w s ≤ grade x w t := by
  apply span_le.mpr
  rintro _ ⟨a, ha, rfl⟩
  exact grade_word _ (ha.trans h)

lemma wt_add (w a b : ι → ℕ) : wt w (a + b) = wt w a + wt w b := by
  simp [wt, mul_add, sum_add_distrib]

lemma word_add (x : ι → Y → K) (a b : ι → ℕ) :
    word x (a + b) = word x a * word x b := by
  simp [word, pow_add, prod_mul_distrib]

lemma grade_mul (hf : f ∈ grade x w s) (hg : g ∈ grade x w t) :
    f * g ∈ grade x w (s + t) := by
  have h : grade x w s * grade x w t ≤ grade x w (s + t) := by
    rw [grade, grade, span_mul_span]
    apply span_le.mpr
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    change word x a * word x b ∈ grade x w (s + t)
    rw [← word_add]
    exact grade_word _ (by rw [wt_add]; exact Nat.add_le_add ha hb)
  exact h (mul_mem_mul hf hg)

lemma grade_pow (hf : f ∈ grade x w s) (k : ℕ) :
    f ^ k ∈ grade x w (s * k) := by
  induction k with
  | zero => rw [pow_zero]; exact grade_one
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact grade_mul ih hf

def unitWord (i : ι) (k : ℕ) : ι → ℕ := fun j => if i = j then k else 0

lemma wt_unit (i : ι) (k : ℕ) : wt w (unitWord i k) = w i * k := by
  simp [wt, unitWord, mul_ite]

lemma word_unit (i : ι) (k : ℕ) : word x (unitWord i k) = x i ^ k := by
  simp [word, unitWord]

lemma grade_var (i : ι) : x i ∈ grade x w (w i) := by
  simpa [word_unit] using grade_word (x := x) (w := w) (s := w i)
    (unitWord i 1) (by simp [wt_unit])

omit [Fintype ι] in
lemma unit_le {a : ι → ℕ} {i : ι} {k : ℕ} (h : k ≤ a i) :
    unitWord i k ≤ a := by
  intro j
  simp only [unitWord]
  split_ifs with he
  · exact he ▸ h
  · exact Nat.zero_le _

/-- A pure-power reduction can always be raised to any larger threshold. -/
lemma upgrade {i : ι} {k m : ℕ} (hk : k ≤ m) (hp : 0 < w i * k)
    (h : x i ^ k ∈ grade x w (w i * k - 1)) :
    x i ^ m ∈ grade x w (w i * m - 1) := by
  have hh := grade_mul h (grade_pow (grade_var (w := w) (x := x) i) (m-k))
  rw [← pow_add, Nat.add_sub_of_le hk, Nat.mul_sub] at hh
  have := Nat.mul_le_mul_left (w i) hk
  exact mono_grade (by omega) hh

end Erdos749.Trellis
