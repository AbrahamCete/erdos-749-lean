import Erdos749.HarborRange

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Harbor
open Trellis

open scoped BigOperators Pointwise
open Function
variable {n l m x y t : ℕ} {S T : Finset (Word n)}
variable {F : State} {η : ℝ}

lemma prefix_card (F : State) (x n : ℕ) (hx : x ≤ 4^n) :
    (box (pile F) x).card ≤ (∑ i ∈ range n, (F i).card) * 17 := by
  rw [sum_mul]
  refine (by_cover _ (range n) (fun i => shell (F i)) ?_).trans
    (sum_le_sum fun i _ => shell_card (F i))
  intro a ha
  obtain ⟨hl,i,hi⟩ := mem_box.mp ha
  have hh := (mem_shell.mp hi).1.1
  have h : i < n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 4)).mp
    (hh.trans_lt (hl.trans_le hx))
  exact ⟨i,mem_range.mpr h,hi⟩

lemma budget_sum {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ i < n, ((F i).card : ℝ) ≤ B*2^i) :
    ((∑ i ∈ range n, (F i).card : ℕ) : ℝ) ≤ B*2^n := by
  induction n with
  | zero => simp [hb]
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_add, pow_succ]
    linarith [ih fun i hi => h i (by omega), h n (Nat.lt_succ_self _)]

lemma history_size {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ i < n, ((F i).card : ℝ) ≤ B*2^i) :
    ((history F n).card : ℝ) ≤ 17 * B * 2^n := by
  apply (Nat.cast_le.mpr (before_card F n)).trans
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith [budget_sum hb h]

theorem thin {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ i, ((F i).card : ℝ) ≤ B*2^i) {x : ℕ} (hx : 0 < x) :
    preCount (pile F) x ≤ 34*B*√(x : ℝ) := by
  let n := Nat.log 4 x
  have he : x ≤ 4^(n+1) := (Nat.lt_pow_succ_log_self (by decide) _).le
  have hl : (2 : ℝ)^n ≤ √(x : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact_mod_cast (show 4^n ≤ x from Nat.pow_log_le_self _ hx.ne')
  apply (Nat.cast_le.mpr (prefix_card F x (n+1) he)).trans
  rw [Nat.cast_mul, Nat.cast_ofNat]
  have hh := budget_sum (n := n+1) hb (fun i _ => h i)
  rw [pow_succ] at hh
  nlinarith

end Erdos749.Harbor
