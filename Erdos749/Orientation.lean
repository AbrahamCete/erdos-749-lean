import Erdos749.FiniteUpper
import Erdos749.Tradeoff

open Finset MeasureTheory Real Filter
open scoped Classical
noncomputable section
namespace Erdos749.Angular

/-!
Diagonal and off-diagonal entries do not have the same weight. Each
ordinary representation has two orientations and therefore pays its
diagonal rebate twice. The single fixed point of reversal, if present,
is accounted for separately.
-/

def bag (F : Finset ℕ) (s : ℕ) := (pairs F).filter (fun p => total p = s)

def factor (g : ℕ) : ℝ := 4 * (g-1:ℝ)
def splitPay (d : Data) (g : ℕ) (p : Pair) :=
  val (d.gainP g) (location p) / factor g

def score (d : Data) (p q : Pair) := onGrid d.kernel (location p) (location q)

def model (d : Data) (g : ℕ) (p q : Pair) :=
  (d.scale:ℝ) + splitPay d g p + splitPay d g q

def rebate (d : Data) (g : ℕ) (p : Pair) := model d g p p - score d p p

def central (d : Data) (g : ℕ) := rebate d g (0,0)

variable {d : Data} {g M : ℕ} {p q : Pair} {s : ℕ} {F : Finset ℕ}

lemma factor_pos (h : 1 < g) : 0 < factor g := by
  have hh : 1 < (g:ℝ) := by exact_mod_cast h
  unfold factor; linarith

lemma split_nn (h : d.Valid g) (p : Pair) : 0 ≤ splitPay d g p :=
  div_nonneg (h.gain _ (location_mem _)) (factor_pos h.gt).le

lemma bound_score (h : d.Valid g) (p q : Pair) : score d p q ≤ model d g p q := by
  have ht := h.slack _ (location_mem p) _ (location_mem q)
  simp only [Data.slackGrid,grid_plus,grid_times,grid_tensor,onGrid,val,Int.cast_mul,
    Int.cast_sub,Int.cast_neg,Int.cast_natCast,Int.cast_one,Int.cast_ofNat,mul_zero,
    add_zero,one_mul,mul_one] at ht
  have hp := factor_pos h.gt
  unfold score model splitPay
  field_simp
  unfold factor
  linarith only [ht]

lemma central_eq (h : p.1 = p.2) : rebate d g p = central d g := by
  have he : location p = location (0,0) := by simp [location,h]
  simp [central,rebate,model,splitPay,score,he]

lemma central_nn (h : d.Valid g) : 0 ≤ central d g :=
  sub_nonneg.mpr (bound_score h _ _)

lemma rebate_eq (h : 1 < g) (d : Data) (p : Pair) :
    val d.credit (location p) + 2*rebate d g p =
      beta g * d.scale + 4*(g:ℝ)*splitPay d g p := by
  have hs : factor g * splitPay d g p = val (d.gainP g) (location p) :=
    mul_div_cancel₀ _ (factor_pos h).ne'
  simp only [Data.gainP, val_plus, val_times, val_along, val, Int.cast_mul, Int.cast_natCast,
    Int.cast_neg, Int.cast_ofNat,mul_zero,add_zero] at hs
  unfold rebate model score beta
  unfold factor at hs
  linarith only [hs]

lemma swap_in_bag (hp : p ∈ bag F s) : p.swap ∈ bag F s := by
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_product.mpr (mem_product.mp hp).symm,
    by simpa [total,add_comm] using he⟩

lemma orientation_le (h : d.Valid g) (p q : Pair) :
    score d p q + (if q = p then rebate d g p else 0) +
      (if q = p.swap then rebate d g p else 0) ≤ model d g p q +
      (if q = p then (if p.1 = p.2 then central d g else 0) else 0) := by
  by_cases he : q = p
  · subst q
    by_cases hp : p.1 = p.2
    · have hq : p = p.swap := Prod.ext hp hp.symm
      rw [← central_eq hp]
      simp only [ite_true, ite_eq_left hq, ite_eq_left hp, rebate]
      linarith
    · have hq : p ≠ p.swap := fun e => hp (congrArg Prod.fst e)
      simp [hq,hp,rebate]
  · simp only [ite_eq_right he,add_zero]
    by_cases hs : q = p.swap
    · subst q
      simp [score,rebate,model,splitPay,location_swap]
    · simpa only [ite_eq_right hs,add_zero] using bound_score h p q

lemma orientation_sum (h : d.Valid g) (hp : p ∈ bag F s) :
    (∑ q ∈ bag F s, score d p q) + 2 * rebate d g p ≤
      (∑ q ∈ bag F s, model d g p q) + (if p.1 = p.2 then central d g else 0) := by
  have hh := sum_le_sum (s := bag F s) fun q _ => orientation_le h p q
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,
    sum_ite_eq' _ _ _, sum_ite_eq' _ _ _,sum_ite_eq' _ _ _,ite_eq_left hp,ite_eq_left (swap_in_bag hp),
    ite_eq_left hp] at hh
  linarith

end Erdos749.Angular
