import Erdos749.FiniteTable

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.FiniteTest

/-!
Quantifier guard. A single cap **independent of precision** for all
finite tests is equivalent to a bounded-representation basis of order
two. This is stronger than the finite criterion with separate caps.
-/

variable {k C M N : ℕ} {A : Set ℕ}

def totalBasis (A : Set ℕ) := ∀ n : ℕ, n ∈ A+A

def asymptoticBasis (A : Set ℕ) := ∀ᶠ n in atTop, n ∈ A+A

lemma dense_of_basis (h : totalBasis A) (k : ℕ) : dense k A := by
  intro n
  have he : box (A+A)ᶜ (n+1) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro i hi
    exact (mem_box.mp hi).2 (h i)
  simp [he]

lemma basis_of_diagonal (hh : ∀ N, test (N+1) C N) :
    ∃ A, limited A C ∧ totalBasis A := by
  obtain ⟨A,hA⟩ := realize (fun _ r z => r ≤ C ∧ z = 0) (by
    intro N
    obtain ⟨F,_,hF⟩ := hh N
    refine ⟨F,?_⟩
    intro n hn
    obtain ⟨h₁,h₂⟩ := hF n (mem_range.mpr hn)
    refine ⟨h₁,?_⟩
    by_contra! h
    have := (Nat.le_mul_of_pos_right (N+1) (Nat.pos_of_ne_zero h)).trans h₂
    omega)
  refine ⟨A, fun n => (hA n).1,?_⟩
  intro n
  by_contra h
  have hu : n ∈ box (A+A)ᶜ (n+1) := mem_box.mpr ⟨by omega,h⟩
  exact (card_pos.mpr ⟨n,hu⟩).ne' (hA n).2

lemma pad_basis (ha : asymptoticBasis A) (hb : bounded A) :
    ∃ B, bounded B ∧ totalBasis B := by
  obtain ⟨C,hc⟩ := bounded_iff.mp hb
  obtain ⟨T,ht⟩ := eventually_atTop.mp ha
  refine ⟨pad T A,bounded_iff.mpr ⟨_,hc.pad T⟩,?_⟩
  intro n
  by_cases hn : n < T
  · exact pad_full A hn
  · exact pad_sum T A (ht _ (not_lt.mp hn))

theorem diagonal_iff :
    (∃ C, ∀ N, test (N+1) C N) ↔ ∃ A, bounded A ∧ asymptoticBasis A := by
  constructor
  · rintro ⟨C,hC⟩
    obtain ⟨A,hc,ha⟩ := basis_of_diagonal hC
    exact ⟨A,bounded_iff.mpr ⟨C,hc⟩,Eventually.of_forall ha⟩
  · rintro ⟨A,hb,ha⟩
    obtain ⟨B,hb',ha'⟩ := pad_basis ha hb
    obtain ⟨C,hc⟩ := bounded_iff.mp hb'
    exact ⟨C,fun N => test_of_infinite hc (dense_of_basis ha' _) N⟩

theorem uniform_iff :
    (∃ C, ∀ k > 0, ∀ N, test k C N) ↔ ∃ A, bounded A ∧ asymptoticBasis A := by
  constructor
  · rintro ⟨C,hC⟩
    exact diagonal_iff.mp ⟨C,fun N => hC (N+1) (Nat.succ_pos _) N⟩
  · rintro ⟨A,hb,ha⟩
    obtain ⟨B,hb',ha'⟩ := pad_basis ha hb
    obtain ⟨C,hc⟩ := bounded_iff.mp hb'
    exact ⟨C,fun k _ => test_of_infinite hc (dense_of_basis ha' k)⟩

theorem basis_supplies_749 (hb : bounded A) (ha : asymptoticBasis A) : erdos_749 := by
  obtain ⟨C,hC⟩ := uniform_iff.mpr ⟨A,hb,ha⟩
  exact finite_iff.mpr fun k hk => ⟨C,hC k hk⟩

/-- A negative answer to #749 would imply the unboundedness required
by the Erdős–Turán basis problem, even arbitrarily far out. -/
theorem erdos_turan_guard (h : ¬ erdos_749) (ha : asymptoticBasis A) (C : ℕ) :
    ∃ᶠ n in atTop, C < sumRep A n := by
  by_contra! hc
  have hb : bounded A := by
    apply Asymptotics.IsBigO.of_bound (C:ℝ)
    filter_upwards [hc] with n hn
    simpa [Real.norm_eq_abs] using (Nat.cast_le (α := ℝ)).mpr hn
  exact h (basis_supplies_749 hb ha)

end Erdos749.FiniteTest
