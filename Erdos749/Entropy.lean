import Erdos749.InnovationCost

open Finset Real Filter Module Erdos749.Packets Erdos749.Projection AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Affine

variable {p a b k u r D R H N : ℕ} {S T : Finset ℕ} {θ ε ρ : ℝ}

variable {F G X : Finset ℕ} {m t : ℚ} {M E : ℝ}

variable {Z : ℕ → Finset ℕ} {n : ℕ} {U V : Finset Line}

variable {σ β B : ℝ} {d : ℕ}

/-!
Logarithmic growth rates, with the harmless shifts 1+aₙ and n+1 to
keep zero terms and the initial index in the same conventions.
-/

def progress (a : ℕ → ℕ) (n : ℕ) := log (1+(a n:ℝ)) / ((n:ℝ)+1)
def entropy (a : ℕ → ℕ) := atTop.limsup (progress a)

variable {f g : ℕ → ℕ}

lemma progress_nn (f : ℕ → ℕ) (n : ℕ) : 0 ≤ progress f n :=
  div_nonneg (log_nonneg (by simp)) (by positivity)

lemma progress_lower (f : ℕ → ℕ) :
    IsBoundedUnder (· ≥ ·) atTop (progress f) :=
  isBoundedUnder_of_eventually_ge (Eventually.of_forall (progress_nn f))

lemma progress_upper (hb : 1 ≤ θ) (hf : ∀ i, (f i:ℝ) ≤ B*θ^i) (hB : 1 ≤ B) (n : ℕ) :
    progress f n ≤ log (1+B)/((n:ℝ)+1) + log θ := by
  have ht : 0 < θ := by linarith
  have hB' : 0 < B := by linarith
  have he : 1+(f n:ℝ) ≤ (1+B)*θ^n := by
    rw [add_mul,one_mul]
    exact add_le_add (one_le_pow₀ hb) (hf n)
  have hl := log_le_log (by positivity) he
  rw [log_mul (by positivity) (by positivity),log_pow] at hl
  unfold progress
  rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
  linarith [log_nonneg hb]

lemma auxiliary_limit (B θ : ℝ) :
    Tendsto (fun n : ℕ => log (1+B)/((n:ℝ)+1) + log θ) atTop (nhds (log θ)) := by
  have hh : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  simpa using ((tendsto_const_nhds (x := log (1+B))).div_atTop hh).add_const (log θ)

lemma entropy_le (hb : 1 ≤ θ) (hf : ∀ i, (f i:ℝ) ≤ B*θ^i) (hB : 1 ≤ B) :
    entropy f ≤ log θ := by
  have he := auxiliary_limit B θ
  rw [← he.limsup_eq]
  exact limsup_le_limsup (Eventually.of_forall (progress_upper hb hf hB))
    (progress_lower f).isCoboundedUnder_le he.isBoundedUnder_le

lemma progress_size (hp : 1 < p) (h : ∀ n : ℕ, f n ≤ p^n) :
    IsBoundedUnder (· ≤ ·) atTop (progress f) := by
  have ht : 1 ≤ (p:ℝ) := by exact_mod_cast hp.le
  have hf : ∀ n : ℕ, (f n:ℝ) ≤ 1*(p:ℝ)^n := fun n => by
    rw [one_mul]; exact_mod_cast h n
  exact isBoundedUnder_of_eventually_le (Eventually.of_forall fun n =>
    (progress_upper ht hf le_rfl n).trans (add_le_add_left
      (div_le_self (log_nonneg (by norm_num)) (by simp)) (log p)))

lemma entropy_mono (h : ∀ n, f n ≤ g n) (hu : IsBoundedUnder (· ≤ ·) atTop (progress g)) :
    entropy f ≤ entropy g := by
  refine limsup_le_limsup (Eventually.of_forall fun n => ?_)
    (progress_lower f).isCoboundedUnder_le hu
  unfold progress
  exact div_le_div_of_nonneg_right (log_le_log (by positivity) (by gcongr; exact h n))
    (by positivity)

lemma entropy_nn (hu : IsBoundedUnder (· ≤ ·) atTop (progress f)) : 0 ≤ entropy f := by
  apply le_limsup_of_le hu
  intro b hb
  obtain ⟨n,hn⟩ := hb.exists
  exact (progress_nn f n).trans hn

lemma budget_below (h : entropy f < θ) (ht : 0 < θ)
    (hu' : IsBoundedUnder (· ≤ ·) atTop (progress f)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n, (f n:ℝ) ≤ B*(exp θ)^n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt h hu')
  let C := ∑ i ∈ range N, (f i:ℝ)
  have hn : ∀ i ∈ range N, 0 ≤ (f i:ℝ) := fun _ _ => by positivity
  have hc : 0 ≤ C := sum_nonneg hn
  have hθ : 1 < exp θ := one_lt_exp_iff.mpr ht
  refine ⟨C+exp θ,by linarith,?_⟩
  intro n
  by_cases hu : n < N
  · have hh : (f n:ℝ) ≤ C := single_le_sum hn (mem_range.mpr hu)
    exact (hh.trans (le_add_of_nonneg_right (exp_pos θ).le)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hθ.le))
  · have hh := hN n (le_of_not_gt hu)
    rw [progress,div_lt_iff₀ (by positivity),log_lt_iff_lt_exp (by positivity),
      mul_comm _ ((n:ℝ)+1),add_mul,one_mul,exp_add,exp_nat_mul] at hh
    exact (show (f n:ℝ) ≤ (exp θ)^n*exp θ by linarith).trans
      (by rw [mul_comm]; gcongr; linarith)

end Erdos749.Affine
