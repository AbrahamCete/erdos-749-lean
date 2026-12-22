import Erdos749.EstuaryShore

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Estuary
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {N₀ : Ω → Finset Ω}
variable {Ξ Ζ : Type} [Fintype Ξ] [Fintype Ζ] [Nonempty Ζ]

def portions (k K : ℕ) := 8*k*K
def track (K : ℕ) := K^2
def Away (k K : ℕ) (N₀ : Ω → Finset Ω) (D : Draw Ω (track K)) :=
  ∀ i j, i.val < portions k K → j.val < portions k K → D.2 j ∉ N₀ (D.1 i)

def debt (K k : ℕ) (N₀ : Ω → Finset Ω) (D : Draw Ω (track K)) : ℝ :=
  if Away k K N₀ D then 1 else 0

lemma portions_le (hk : 16*k ≤ K) : portions k K ≤ track K := by
  rw [portions, track, sq]
  exact Nat.mul_le_mul_right _ (by omega)

omit [Fintype Ω] [Nonempty Ω] in
lemma debt_eq (hk : 16*k ≤ K) (N₀ : Ω → Finset Ω) (D : Draw Ω (track K)) :
    debt K k N₀ D = lost N₀ (initial (portions_le hk) D) := by
  unfold debt lost
  congr 1
  apply propext
  constructor
  · intro h i j
    exact h (Fin.castLE (portions_le hk) i) (Fin.castLE (portions_le hk) j) i.isLt j.isLt
  intro h i j hi hj
  exact h ⟨i.val,hi⟩ ⟨j.val,hj⟩

lemma coupon (k : ℕ) :
    exp ((↑(k+1:ℕ):ℝ)^2) * exp (-16*(↑(k+1:ℕ):ℝ)^2) ≤ (1/8:ℝ)^(k+1) := by
  rw [← exp_add]
  have he : exp (-3) ≤ (1/8:ℝ) := by
    rw [exp_neg, inv_eq_one_div, one_div_le_one_div (by positivity) (by norm_num)]
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) exp_one_gt_two.le 3
    rw [← exp_nat_mul] at hh
    norm_num at hh
    exact hh
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le he (k+1))
  rw [← exp_nat_mul,exp_le_exp]
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) k]

variable (G : Ξ → Ζ → Ω → Finset Ω)
def charge (K k : ℕ) (σ : Ξ) (D : Draw Ω (track K)) :=
  exp ((k:ℝ)^2) * ∑ z, debt K k (G σ z) D

def toll (K : ℕ) (σ : Ξ) (D : Draw Ω (track K)) :=
  ∑ j ∈ range (K/16), charge G K (j+1) σ D

omit [Fintype Ξ] [Fintype Ω] [Nonempty Ω] [Nonempty Ζ] in
lemma charge_nonneg (K k : ℕ) (σ : Ξ) (D : Draw Ω (track K)) : 0 ≤ charge G K k σ D := by
  apply mul_nonneg (exp_pos _).le
  apply sum_nonneg
  intro i _
  unfold debt
  split <;> norm_num

omit [Fintype Ξ] [Fintype Ω] [Nonempty Ω] [Nonempty Ζ] in
lemma toll_nonneg (K : ℕ) (σ : Ξ) (D : Draw Ω (track K)) : 0 ≤ toll G K σ D :=
  sum_nonneg (fun _ _ => charge_nonneg ..)

omit [Fintype Ξ] [Nonempty Ζ] in
lemma charge_total (hc : Fintype.card Ω = K^2*d) (hb : ∀ σ z, Balanced (G σ z) d)
    (σ : Ξ) (hk : k ∈ range (K/16)) :
    ∑ D, charge G K (k+1) σ D ≤
      (1/8:ℝ)^(k+1) * (Fintype.card Ζ * (Fintype.card (Draw Ω (track K)):ℝ)) := by
  have he : 16*(k+1) ≤ K := by have := mem_range.mp hk;omega
  unfold charge
  rw [← mul_sum,Finset.sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right (coupon k) (by positivity))
  rw [mul_assoc, mul_left_comm (exp (-16*(_ : ℝ)^2)),← nsmul_eq_mul,← card_univ,← sum_const]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply sum_le_sum
  intro z _
  simp_rw [debt_eq he]
  exact shore (hb σ z) hc he (portions_le he)

end Erdos749.Estuary
