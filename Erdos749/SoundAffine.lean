import Erdos749.ReedSpread

/-! A single affine image for a family of auxiliary progression tests.
The affine parameters include the zero slope during the variance test. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

def move (a : K × K) (x : K) := a.1 * x + a.2

omit [DecidableEq K] in
lemma one_move {x : K} (f : K → ℝ) :
    (𝔼 a : K × K, f (move a x)) = 𝔼 z, f z := by
  rw [← univ_product_univ,expect_product]
  have h (c : K) : (𝔼 d, f (move (c,d) x)) = 𝔼 z, f z :=
    Fintype.expect_equiv (Equiv.addLeft (c*x)) _ _ (fun _ => rfl)
  simp_rw [h]
  exact expect_const univ_nonempty _

def double {x y : K} (h : x ≠ y) : (K × K) ≃ K × K where
  toFun a := (move a x,move a y)
  invFun z := ((z.1-z.2)/(x-y),z.1-(z.1-z.2)/(x-y)*x)
  left_inv := by
    rintro ⟨a,b⟩
    ext <;> simp only [move] <;> field_simp [sub_ne_zero.mpr h] <;> ring
  right_inv := by
    rintro ⟨a,b⟩
    ext <;> simp only [move] <;> field_simp [sub_ne_zero.mpr h] <;> ring

omit [DecidableEq K] in
lemma two_moves {x y : K} (h : x ≠ y) (f g : K → ℝ) :
    (𝔼 a : K × K, f (move a x) * g (move a y)) = (𝔼 z, f z) * 𝔼 z, g z := by
  rw [Fintype.expect_mul_expect,← expect_product',univ_product_univ]
  exact Fintype.expect_equiv (double h) _ _ (fun _ => rfl)

def test (X : Finset K) (x : K) (a : K × K) : ℝ :=
  if move a x ∈ X then 1 else 0

def mass (X : Finset K) : ℝ := (#X : ℝ) / Fintype.card K

omit [Field K] in
lemma mass_eq (X : Finset K) : (𝔼 z, if z ∈ X then (1:ℝ) else 0) = mass X := by
  rw [expect_eq_sum_div_card,sum_boole,filter_mem_eq_inter,univ_inter,card_univ,mass]

lemma score (B X : Finset K) : Hits B (test X) (mass X) 1 where
  positive := by unfold mass; positivity
  first x _ := by
    rw [one_mul,← mass_eq]
    exact one_move (fun z => if z ∈ X then 1 else 0)
  square x _ := by
    unfold test
    simp only [ite_pow,one_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    rw [← mass_eq]
    exact (one_move (fun z => if z ∈ X then 1 else 0)).le
  cross x _ y _ h := by
    rw [sq,← mass_eq]
    exact (two_moves h (fun z => if z ∈ X then 1 else 0)
      (fun z => if z ∈ X then 1 else 0)).le

def shiftError (B X : Finset K) (a : K × K) :=
  (trials B (test X) a - #B * mass X)^2

lemma shiftError_mean (B X : Finset K) : (𝔼 a, shiftError B X a) ≤ #B := by
  have hh : mass X ≤ 1 := by
    rw [mass,div_le_one (by positivity)]
    exact_mod_cast card_le_univ X
  unfold shiftError
  refine (score B X).variance.trans ?_
  simpa using mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) #B)

lemma forbidden_mean (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    (𝔼 a : K × K, if a.1 = 0 then (1:ℝ) else 0) ≤ 1/2 := by
  rw [← univ_product_univ,expect_product]
  change (𝔼 x : K, 𝔼 _ : K, if x = 0 then (1:ℝ) else 0) ≤ _
  simp_rw [expect_const univ_nonempty]
  rw [expect_eq_sum_div_card, sum_ite_eq', ite_eq_left (mem_univ _), card_univ]
  have h : (2 : ℝ) ≤ Fintype.card K := by
    exact_mod_cast Fintype.one_lt_card (α:=K)
  gcongr

omit [Fintype K] [DecidableEq K] in
lemma move_inj {a : K × K} (ha : a.1 ≠ 0) : Function.Injective (move a) := by
  intro x y he
  exact mul_left_cancel₀ ha (add_right_cancel he)

theorem flat_sample (B : Finset K) (A : Finset (Finset K)) (m : ℕ)
    (hm : 0 < m) (hB : 2 * #A * m^2 < #B) :
    ∃ a : K × K, a.1 ≠ 0 ∧ ∀ X ∈ A,
      (#(B.image (move a) ∩ X) : ℝ) ≤ #B * mass X + #B / (m : ℝ) := by
  let c : ℝ := (#B : ℝ) / m
  have hp : (0:ℝ) < #B := by exact_mod_cast Nat.lt_of_le_of_lt (by omega) hB
  have hc : 0 < c := by unfold c; positivity
  have hs : (#A : ℝ) * #B < c^2 / 2 := by
    have H : 2 * (#A : ℝ) * m^2 < #B := by exact_mod_cast hB
    unfold c
    rw [div_pow,lt_div_iff₀ (by norm_num),lt_div_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right H hp]
  let cost (a : K × K) := (if a.1 = 0 then (1:ℝ) else 0) * c^2 +
    ∑ X ∈ A, shiftError B X a
  have hcost : (𝔼 a, cost a) < c^2 := by
    unfold cost
    rw [expect_add_distrib,← expect_mul,expect_sum_comm]
    have hu := sum_le_card_nsmul A (fun X => 𝔼 a, shiftError B X a) (#B : ℝ)
      (fun X _ => shiftError_mean B X)
    rw [nsmul_eq_mul] at hu
    linarith [mul_le_mul_of_nonneg_right (forbidden_mean K) (sq_nonneg c)]
  obtain ⟨a,_,ha⟩ := exists_lt_of_expect_lt univ_nonempty hcost
  have hh (X : Finset K) (_ : X ∈ A) : 0 ≤ shiftError B X a := sq_nonneg _
  unfold cost at ha
  have hz : a.1 ≠ 0 := by
    intro he
    simp only [he,↓reduceIte,one_mul] at ha
    linarith [sum_nonneg hh]
  simp only [hz,↓reduceIte,zero_mul,zero_add] at ha
  refine ⟨a,hz,fun X hX => ?_⟩
  have ht := (single_le_sum hh hX).trans_lt ha
  have hcard : (#(B.image (move a) ∩ X) : ℝ) = trials B (test X) a := by
    unfold trials test
    rw [sum_boole,← filter_mem_eq_inter,filter_image,card_image_of_injective _ (move_inj hz)]
  rw [hcard]
  unfold shiftError at ht
  change _ ≤ _ + c
  nlinarith

end Erdos749.Sound
