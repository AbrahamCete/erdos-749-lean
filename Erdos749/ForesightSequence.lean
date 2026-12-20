import Erdos749.ForesightBill

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Foresight
open Trellis Harbor

open scoped BigOperators
variable {α : ℕ → Type} {i j m n : ℕ} {b : ℝ} {Ω : Type} [Fintype Ω]
variable {C : Cost α} {F G : State α} {R : Rule α}

lemma debit (hb : 0 < b) (h : energy C b F n ≤ 64^n) (hn : 2 ≤ n) (u : Context n) :
    (total C F n n u : ℝ) ≤ 16*b*√(n:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he : n ∈ range (n^2) := mem_range.mpr (by nlinarith)
  have hs : bill C b F n n u ≤ 64^n := by
    refine le_trans (single_le_sum (f := bill C b F n n)
      (fun _ _ => (exp_pos _).le) (mem_univ u)) ?_
    apply le_trans _ h
    exact single_le_sum (f := fun m => ∑ v, bill C b F n m v)
      (fun _ _ => sum_nonneg (fun _ _ => (exp_pos _).le)) he
  rw [bill, ← log_le_log_iff (by positivity) (by positivity), log_exp, log_pow,
    show (64:ℝ) = 2^6 by norm_num, log_pow] at hs
  push_cast at hs
  have hh : √(n:ℝ)*(total C F n n u:ℝ) ≤ 16*n*b := by
    apply (div_le_iff₀ hb).mp
    nlinarith [log_two_lt_d9]
  apply le_of_mul_le_mul_left _ (sqrt_pos_of_pos hn')
  nlinarith [congrArg (fun x => b*x) (sq_sqrt hn'.le)]

lemma roll (h : ∀ j < i, step C b F j (F j) ≤ 64^(j+1)) :
    energy C b F i ≤ 64^i := by
  cases i with
  | zero => simp [energy]
  | succ i => rw [advance]; exact h i (by omega)

theorem sequence [∀ i, Nonempty (α i)] (hb : 0 < b) (h : Delayed C)
    (det : ∀ n F G, (∀ i < n, F i = G i) → ∀ x, R n F x → R n G x)
    (localDraw : ∀ n F, (∀ i < n, R i F (F i)) → Obtainable C b n (R n F)) :
    ∃ F, (∀ n, R n F (F n)) ∧ ∀ n ≥ 2, ∀ u, (total C F n n u : ℝ) ≤ 16*b*√(n:ℝ) := by
  let T (n : ℕ) (F : State α) (x : α n) := R n F x ∧ step C b F n x ≤ 64^(n+1)
  have he : ∃ F, ∀ n, T n F (F n) := by
    apply serial T
    · intro n F G hFG x hx
      exact ⟨det n F G hFG x hx.1,by rw [← step_eq hFG]; exact hx.2⟩
    intro n F hF
    exact afford h (roll (fun i hi => (hF i hi).2)) (localDraw n F fun i hi => (hF i hi).1)
  obtain ⟨F,hF⟩ := he
  exact ⟨F,fun n => (hF n).1,fun n hn => debit hb (roll fun j _ => (hF j).2) hn⟩

end Erdos749.Foresight
