import Erdos749.TideMean

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise ComplexConjugate
noncomputable section
namespace Erdos749.Tide

variable {a b d i j k l m n N M P D L T K C : ℕ} {A : Set ℕ} {c u v : ℝ}
/-! The reference fourth powers allow both a square-root edge
singularity and a white-noise floor across the circle. -/

def weight (N i : ℕ) : ℝ := (N : ℝ)^2 / (i : ℝ)^2 + N

lemma grains (N : ℕ) (hd : 0 < D) (hl : D ≤ L) :
    ∑ i ∈ Ico D L, (N : ℝ)^2 / (i : ℝ)^2 ≤ 2*(N : ℝ)^2 / D := by
  let f (i : ℕ) := -(2*(N : ℝ)^2 / i)
  calc
    _ ≤ ∑ i ∈ Ico D L, (f (i+1) - f i) := by
      refine sum_le_sum fun i hi => ?_
      have hx : (1 : ℝ) ≤ i := by exact_mod_cast hd.trans_le (mem_Ico.mp hi).1
      have hy : (0 : ℝ) < i := by linarith
      unfold f
      push_cast
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg (N : ℝ))]
    _ ≤ _ := by
      rw [sum_Ico_sub _ hl]
      unfold f
      linarith [show 0 ≤ 2*(N : ℝ)^2 / L by positivity]

lemma bins (hd : 0 < D) (hn : 0 < N) (hl : D ≤ L) (hu : D*(L-1) ≤ 2*N+1) :
    ∑ i ∈ Ico D L, weight N i ≤ 5*(N : ℝ)^2 / D := by
  have hc : D*(L-D) ≤ 3*N := by
    have := (Nat.mul_le_mul_left D (show L-D ≤ L-1 by omega)).trans hu
    omega
  have hv : (L-D : ℕ) * (N : ℝ) ≤ 3*(N : ℝ)^2 / D := by
    rw [le_div_iff₀ (by positivity)]
    have hs : (D : ℝ) * (L-D : ℕ) ≤ 3*N := by exact_mod_cast hc
    nlinarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) N)]
  unfold weight
  rw [sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul]
  exact (add_le_add (grains N hd hl) hv).trans_eq (by ring)

def pin {P : ℕ} [NeZero P] (k : ZMod P) : ℕ × Bool :=
  (freq k, decide (k.val ≤ (-k).val))

lemma pin_inj {P : ℕ} [NeZero P] : Function.Injective (pin (P:=P)) := by
  intro i j h
  have h₁ : freq i = freq j := congrArg Prod.fst h
  have h₂ : (i.val ≤ (-i).val) ↔ (j.val ≤ (-j).val) := by
    simpa [pin] using congrArg Prod.snd h
  unfold freq at h₁
  by_cases hh : i.val ≤ (-i).val
  · rw [min_eq_left hh, min_eq_left (h₂.mp hh)] at h₁
    exact ZMod.val_injective _ h₁
  · rw [min_eq_right (le_of_not_ge hh), min_eq_right (le_of_not_ge (mt h₂.mpr hh))] at h₁
    exact neg_injective (ZMod.val_injective _ h₁)

theorem weight_sum (hd : 0 < D) (hn : 0 < N) (hw : D*D ≤ 2*N+1) :
    ∑ i ∈ belt (2*N+1) D, weight N (freq i) ≤ 10*(N : ℝ)^2 / D := by
  let L := (2*N+1)/D + 1
  have hl : D ≤ L := ((Nat.le_div_iff_mul_le hd).mpr hw).trans (Nat.le_succ _)
  have hu : D*(L-1) ≤ 2*N+1 := Nat.mul_div_le _ _
  let f (p : ℕ × Bool) := weight N p.1
  calc
    _ ≤ ∑ p ∈ (Ico D L) ×ˢ (univ : Finset Bool), f p := by
      refine sum_le_sum_of_injOn pin pin_inj.injOn ?_ (fun _ _ => le_rfl) ?_
      · intro p hp
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
        obtain ⟨hh,hj⟩ := (mem_filter.mp hi).2
        rw [mul_comm] at hj
        exact mem_product.mpr ⟨mem_Ico.mpr ⟨hh,Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd).mpr hj)⟩,
          mem_univ _⟩
      · intro p _ _
        unfold f weight
        positivity
    _ = 2 * ∑ i ∈ Ico D L, weight N i := by
      rw [sum_product, mul_sum]
      simp [f]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (bins hd hn hl hu) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
      (by ring)

end Erdos749.Tide
