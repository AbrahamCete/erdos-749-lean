import Erdos749.TrellisPivots

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis

open scoped Pointwise
open Submodule Module
variable {K Y : Type} [Field K] {d : ℕ} {S T : Finset (Fin d)}
variable {j : Fin d → Fin d} {i k a b : Fin d} {x y : Fin d → Y → K}


def chart (x : Fin d → Y → K) (a : Fin d) : Y → K := ∑ i, x i ^ power a i

def curve (u : Fin d → K) (a : Fin d) : K := ∑ i, u i ^ power a i

def limit (d : ℕ) : ℕ := degree d ^ d

lemma power_big (a i : Fin d) : 1 < power a i := by
  apply one_lt_pow₀ (by decide : 1 < 2)
  positivity

lemma power_cheaper (hj : StrictMonoOn j S) (hi : i ∈ S) (ha : a ≤ j i)
    (h : a < j i ∨ k ≠ i) :
    mass S j k * power a k < mass S j i * power (j i) i := by
  by_cases hk : k = i
  · subst k
    exact Nat.mul_lt_mul_of_pos_left (power_lt (h.resolve_right (not_not.mpr rfl)))
      (mass_pos _)
  have he : power a k ≤ power (j i) k := ha.eq_or_lt.elim
    (fun e => le_of_eq (congrArg (fun t => power t k) e)) (fun e => (power_lt e).le)
  exact (Nat.mul_le_mul_left _ he).trans_lt (peak hj hi hk)

lemma row_low (hj : StrictMonoOn j S) (hi : i ∈ S) :
    right x (chart x) (j i).val ≤ grade x (mass S j)
      (mass S j i * power (j i) i - 1) := by
  apply sup_le
  · apply sup_le (Submodule.one_le.mpr grade_one)
    apply span_le.mpr
    rintro _ ⟨k, _, rfl⟩
    have hh : mass S j k < mass S j i * power (j i) i := by
      by_cases hk : k = i
      · subst k
        exact (Nat.mul_one _).symm.trans_lt
          (Nat.mul_lt_mul_of_pos_left (power_big _ _) (mass_pos _))
      exact (Nat.le_mul_of_pos_right _ (power_pos _ _)).trans_lt (peak hj hi hk)
    exact mono_grade (Nat.le_sub_one_of_lt hh) (grade_var k)
  · apply span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    change a < j i at ha
    apply Submodule.sum_mem
    intro k _
    exact mono_grade (Nat.le_sub_one_of_lt (power_cheaper (k := k) hj hi ha.le (.inl ha)))
      (grade_pow (grade_var k) _)

lemma tail_low (hj : StrictMonoOn j S) (hi : i ∈ S) :
    (∑ k ∈ univ.erase i, x k ^ power (j i) k) ∈ grade x (mass S j)
      (mass S j i * power (j i) i - 1) := by
  apply Submodule.sum_mem
  intro k hk
  exact mono_grade (Nat.le_sub_one_of_lt (peak hj hi (mem_erase.mp hk).1))
    (grade_pow (grade_var k) _)

lemma lower_column (hi : i ∉ columns x) :
    x i ∈ grade x (mass S j) (mass S j i - 1) := by
  have hh : left x (i.val+1) ≤ grade x (mass S j) (mass S j i - 1) := by
    apply sup_le (Submodule.one_le.mpr grade_one)
    apply span_le.mpr
    rintro _ ⟨k, hk, rfl⟩
    change i < k at hk
    exact mono_grade (Nat.le_sub_one_of_lt (mass_lt hk)) (grade_var _)
  exact hh (column_out hi)

/-- Low rank of the coordinate functions is the affine incidence hypothesis.
There is no dependence on the characteristic, even for small fields. -/
theorem flat [Fintype Y] (sep : ∀ a b, (∀ i, x i a = x i b) → a = b)
    (hr : finrank K (right x (chart x) d) ≤ d+1) :
    Fintype.card Y ≤ limit d := by
  cases isEmpty_or_nonempty Y with
  | inl he => simp
  | inr he =>
    obtain ⟨j, hj, hj'⟩ := pivots hr
    let w := mass (columns x) j
    have h : Reduction x w (degree d) := by
      intro i
      have hw : 0 < w i := mass_pos _
      have hd : 0 < degree d := by unfold degree; positivity
      refine ⟨Nat.mul_pos hw hd, ?_⟩
      by_cases hi : i ∈ columns x
      · apply upgrade (power_le (j i) i) (Nat.mul_pos hw (power_pos _ _))
        have hh := row_low hj hi (hj' i hi)
        rw [chart, ← add_sum_erase _ _ (mem_univ i)] at hh
        simpa using (grade x w _).sub_mem hh (tail_low hj hi)
      · apply upgrade (Nat.one_le_of_lt hd) (by rwa [Nat.mul_one])
        rw [pow_one, Nat.mul_one]
        exact lower_column hi
    simpa [limit] using h.bound sep

end Erdos749.Trellis
