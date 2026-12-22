import Erdos749.BeaconSupply

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Beacon
open Trellis Trident
open Packets.Lift (Slopes)


variable {a b c d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

open Real (exp log)
variable {Q S Ω : Type} [Fintype Q] [Fintype Ω] [Nonempty Ω]

lemma prefer (x : Q → ℝ) (r : Ω → Q → ℝ)
    (h : ∀ q, (𝔼 w, exp (r w q)) ≤ 1) :
    ∃ w, ∑ q, exp (x q + r w q) ≤ ∑ q, exp (x q) := by
  let f (w : Ω) := ∑ q, exp (x q + r w q)
  have he : (𝔼 w, f w) ≤ ∑ q, exp (x q) := by
    unfold f
    rw [avg_sum]
    apply sum_le_sum
    intro q _
    simp only [Real.exp_add,← mul_expect]
    simpa using mul_le_mul_of_nonneg_left (h q) (Real.exp_pos (x q)).le
  rw [expect_eq_sum_div_card,div_le_iff₀ (by positivity)] at he
  obtain ⟨w,_,hw⟩ := exists_le_of_sum_le (f:=f) (g:=fun _ => ∑ q, exp (x q))
    univ_nonempty (by rw [sum_const,nsmul_eq_mul,mul_comm]; exact he)
  exact ⟨w,hw⟩

/-- All profiles, all prefixes. The state and therefore the next tests
can depend arbitrarily on the full past, but not on the current response. -/
theorem follow (start : S) (step : S → Ω → S) (r : S → Ω → Q → ℝ)
    (h : ∀ s q, (𝔼 w, exp (r s w q)) ≤ 1) :
    ∃ (s : ℕ → S) (w : ℕ → Ω), s 0 = start ∧ (∀ i, s (i+1) = step (s i) (w i)) ∧
      ∀ n q, ∑ i ∈ range n, r (s i) (w i) q ≤ log (Fintype.card Q) := by
  choose select hs using fun (s : S) (x : Q → ℝ) => prefer x (r s) (h s)
  let next (y : S × (Q → ℝ)) :=
    let w := select y.1 y.2
    (step y.1 w,fun q => y.2 q + r y.1 w q)
  let Y : ℕ → S × (Q → ℝ) := Nat.rec (start,fun _ => 0) (fun _ y => next y)
  let w (i : ℕ) := select (Y i).1 (Y i).2
  have he (n : ℕ) (q : Q) : ∑ i ∈ range n, r (Y i).1 (w i) q = (Y n).2 q := by
    induction n with
    | zero => rw [range_zero,sum_empty];rfl
    | succ n ih => rw [sum_range_succ,ih]
  have hu (n : ℕ) : ∑ q, exp ((Y n).2 q) ≤ Fintype.card Q := by
    induction n with
    | zero =>
      change ∑ _ : Q, exp 0 ≤ (Fintype.card Q : ℝ)
      simp
    | succ n ih => exact (hs (Y n).1 (Y n).2).trans ih
  refine ⟨fun i => (Y i).1,w,rfl,fun _ => rfl,?_⟩
  intro n q
  have : Nonempty Q := ⟨q⟩
  rw [he,Real.le_log_iff_exp_le (by positivity)]
  exact (single_le_sum (f:=fun a => exp ((Y n).2 a))
    (fun _ _ => (Real.exp_pos _).le) (mem_univ q)).trans (hu n)

end Erdos749.Beacon
