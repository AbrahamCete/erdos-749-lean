import Erdos749.SplitMates

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Split

/-! The two budgets use the same high rows. An inactive primary
allows a single auxiliary repair for all primary labels. -/

variable {k l : ℕ} {s t : ℝ} {on : ℕ → Prop}

lemma Rate.cut (a : Rate s t) (ha : Tuned on s) (hk : start ≤ k) (hl : start ≤ l)
    (hc : Active on t k l) : s*(l:ℝ)^2 ≤ t*((k:ℝ)^2+l^2) := by
  have he : (clock on l:ℝ) ≤ 1+bits t k+bits t l := by exact_mod_cast hc
  linarith only [(ha l).1,he,a.upper hk,a.upper hl,late hk,late hl]

lemma first_cut (hk : start ≤ k) (hl : start ≤ l) (ha : Active first e k l) :
    (1+r)*(l:ℝ)^2 ≤ (k:ℝ)^2 := by
  have he := primary.cut first_tuned hk hl ha
  rw [← e_eq] at he
  apply le_of_mul_le_mul_left _ (by linarith [e_window] : 0 < e)
  linarith only [he]

lemma second_cut (hk : start ≤ k) (hl : start ≤ l) (ha : Active second r k l) :
    (1+r/2)*(l:ℝ)^2 ≤ (k:ℝ)^2 := by
  have he := aux.cut second_tuned hk hl ha
  unfold b at he
  apply le_of_mul_le_mul_left _ (by linarith [r_window] : 0 < r)
  linarith only [he]

lemma aux_room (hk : start ≤ k) : 255/1000*(k:ℝ)^2 ≤ bits r k := by
  linarith only [aux.lower hk,late hk,
    mul_le_mul_of_nonneg_right (late hk) (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_right r_window.1.le (sq_nonneg (k:ℝ))]

lemma both_active (hk : start ≤ k) (hl : start ≤ l) (ha : Active first e k l) :
    Active second r k l := by
  have he : (clock second l:ℝ) ≤ 1+bits r k+bits r l := by
    linarith only [first_cut hk hl ha,aux_room hk,aux_room hl,(second_tuned l).2,
      mul_le_mul_of_nonneg_right b_window.2.le (sq_nonneg (l:ℝ)),
      mul_le_mul_of_nonneg_right r_window.1.le (sq_nonneg (l:ℝ)),
      mul_le_mul_of_nonneg_right (late hl) (Nat.cast_nonneg (α := ℝ) l),late hl]
  exact_mod_cast he

def Price (A D : ℕ → ℕ) (k l : ℕ) :=
  3*(A k+A l)+2*l^2+6*k+16 ≤ (A k-20*k)+2*k^2+2*D l

lemma price_of {A D : ℕ → ℕ}
    (h : 2*(A k:ℝ)+3*A l+2*(l:ℝ)^2+26*k+16 ≤ 2*(k:ℝ)^2+2*D l) : Price A D k l := by
  have he : 2*A k+3*A l+2*l^2+26*k+16 ≤ 2*k^2+2*D l := by exact_mod_cast h
  unfold Price
  omega

lemma budget_upper (hk : start ≤ k) : (budget k:ℝ)+128*k ≤ c*(k:ℝ)^2 := by
  unfold budget c
  push_cast
  linarith only [primary.upper hk,aux.upper hk]

lemma joint_price (hk : start ≤ k) (hl : start ≤ l) (ha : Active first e k l) :
    Price budget (fun i => i^2) k l := by
  have he := mul_le_mul_of_nonneg_left (first_cut hk hl ha)
    (by linarith [c_lt] : 0 ≤ 2-2*c)
  rw [← mul_assoc,shift_primary] at he
  apply price_of
  push_cast
  linarith only [he,budget_upper hk,budget_upper hl,late hk,late hl]

lemma aux_price (hk : start ≤ k) (hl : start ≤ l) (ha : Active second r k l) :
    Price (bits r) (clock second) k l := by
  have he := mul_le_mul_of_nonneg_left (second_cut hk hl ha)
    (by linarith [r_window] : 0 ≤ 2-2*r)
  rw [← mul_assoc,shift_aux] at he
  unfold h at he
  apply price_of
  linarith only [he,aux.upper hk,aux.upper hl,(second_tuned l).1,late hk,late hl]

end Erdos749.Split
