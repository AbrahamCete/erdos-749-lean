import Erdos749.ProductMoment
import Mathlib.Algebra.Order.Chebyshev

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Multiplicative

variable {F G : Finset ℕ} {C H L : ℕ}

/-!
A high power detects much more than the first moment: even a
noninjective encoding can be bounded by tensoring its power sums.
-/

def power (F : Finset ℕ) (q : ℕ) := ∑ x ∈ F, x^q

theorem power_lower (hd : 2 ≤ F.card) (hc : ∀ n, ways F F n ≤ C)
    (q : ℕ) : F.card^(2*q+1) ≤ (24*C)^q*power F q := by
  cases q with
  | zero => simp [power]
  | succ k =>
    have hh := Nat.pow_le_pow_left (weight_bound hd hc) (k+1)
    have he := pow_sum_le_card_mul_sum_pow (s := F) (f := id) (fun _ _ => Nat.zero_le _) k
    simp only [id_eq,Nat.cast_id] at he
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (lt_of_lt_of_le (by decide) hd) k)
    calc
      _ = (F.card^3)^(k+1) := by rw [← pow_add,← pow_mul]; congr 1; omega
      _ ≤ ((24*C)*totalWeight F)^(k+1) := hh
      _ = (24*C)^(k+1)*(totalWeight F)^(k+1) := mul_pow _ _ _
      _ ≤ (24*C)^(k+1)*(F.card^k *power F (k+1)) := Nat.mul_le_mul_left _ he
      _ = _ := by ring

lemma step_power (n q : ℕ) :
    n^(q+1)+(q+1)*n^q ≤ (n+1)^(q+1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hi := Nat.mul_le_mul_right n ih
    have hm := Nat.pow_le_pow_left (Nat.le_succ n) (q+1)
    simp only [Nat.succ_eq_add_one,pow_succ] at hi hm ⊢
    linarith only [hi,hm]

lemma power_range (H q : ℕ) :
    (q+1)*(∑ n ∈ range H, n^q) ≤ H^(q+1) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [sum_range_succ,mul_add]
    exact (Nat.add_le_add_right ih _).trans (step_power H q)

end Erdos749.Multiplicative
