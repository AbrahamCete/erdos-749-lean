import Erdos749.BranchWindow

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Projection

variable {F G : Finset ℕ} {p q a b k s D T : ℕ}

variable {L : Finset ℕ} {R n r : ℕ} {Z : ℕ → Finset ℕ} {E M θ ε δ : ℝ}

/-!
Small relative errors. For every prescribed exponential rate θ>1, a
fixed (not vanishing) fraction of exceptions per step is allowed. As
this fraction tends to zero one obtains subexponential growth.
-/

lemma initial_budget (Z : ℕ → Finset ℕ) (r : ℕ) (ht : 1 < θ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ j < r, ((Z j).card:ℝ) ≤ B*θ^j := by
  let f := fun j => ((Z j).card:ℝ)
  let B := 1 + ∑ j ∈ range r, f j
  have hn : ∀ j ∈ range r, 0 ≤ f j := fun j _ => Nat.cast_nonneg _
  have hb : 1 ≤ B := le_add_of_nonneg_right (sum_nonneg hn)
  refine ⟨B,hb,?_⟩
  intro j hj
  exact ((single_le_sum hn (mem_range.mpr hj)).trans
    (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))).trans
    (le_mul_of_one_le_right (by linarith : 0 ≤ B) (one_le_pow₀ ht.le))

lemma past_bound {B : ℝ} (ht : 1 < θ) (hm : B*θ^n ≤ M)
    (ih : ∀ j < n, ((Z j).card:ℝ) ≤ B*θ^j) {j : ℕ} (hj : 0 < j) (hn : j ≤ n) :
    ((Z (n-j)).card:ℝ)*θ^j ≤ M := by
  have hp : 0 < θ := by linarith
  refine (mul_le_mul_of_nonneg_right (ih (n-j) (by omega)) (pow_nonneg hp.le j)).trans ?_
  rwa [mul_assoc,← pow_add,Nat.sub_add_cancel hn]

theorem relative_rate (L : Finset ℕ) (R k : ℕ) (ht : 1 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Z : ℕ → Finset ℕ, (∀ n, Cap (Z n) k) →
      (∀ᶠ j in atTop, Step Z L R (δ*(Z (j+1)).card) j) →
      ∃ B : ℝ, 1 ≤ B ∧ ∀ n : ℕ, ((Z n).card:ℝ) ≤ B*θ^n := by
  obtain ⟨r,d,_,hd,hw⟩ := finite_window L R k ht (by norm_num : (0:ℝ) < 1/2)
  refine ⟨d,hd,?_⟩
  intro Z hc hs
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  obtain ⟨B,hb,hi⟩ := initial_budget Z (N+r) ht
  have hb' : 0 < B := by linarith
  refine ⟨B,hb,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < N+r
    · exact hi n hn
    by_contra! h
    let M := ((Z n).card:ℝ)
    have hm : B*θ^n ≤ M := h.le
    have hu : θ^n ≤ M := (le_mul_of_one_le_left
      (pow_nonneg (by linarith : 0 ≤ θ) n) hb).trans hm
    have hw' : Window Z L R θ d M n r := by
      refine ⟨by omega,(pow_le_pow_right₀ ht.le (by omega : r ≤ n)).trans hu,
        fun j hj hj' => past_bound ht hm ih hj (by omega),?_⟩
      intro j hj hj'
      apply (hN j (by omega)).mono
      apply mul_le_mul_of_nonneg_left _ hd.le
      rcases eq_or_lt_of_le (by omega : j+1 ≤ n) with he|hl
      · rw [he]
      · exact (ih (j+1) hl).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht.le hl.le)
          hb'.le).trans hm)
    have hn' := hw hw' (Z n) Subset.rfl (hc n)
    have hp : 1 ≤ M := (one_le_pow₀ ht.le).trans hu
    change M ≤ 1/2*M at hn'
    linarith only [hn',hp]

theorem relative_power (L : Finset ℕ) (R k : ℕ) {u : ℕ} (hu : 0 < u) (hp : 1 < p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Z : ℕ → Finset ℕ, (∀ n, Cap (Z n) k) →
      (∀ᶠ j in atTop, Step Z L R (δ*(Z (j+1)).card) j) →
      ∃ K : ℕ, ∀ n : ℕ, (Z n).card^u ≤ K*p^n := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  let θ := (p:ℝ)^((u:ℝ)⁻¹)
  have ht : 1 < θ := Real.one_lt_rpow hp' (by positivity)
  have he : θ^u = p := rpow_inv_natCast_pow (Nat.cast_nonneg _) hu.ne'
  obtain ⟨δ,hd,h⟩ := relative_rate L R k ht
  refine ⟨δ,hd,?_⟩
  intro Z hc hs
  obtain ⟨B,_,hb⟩ := h Z hc hs
  refine ⟨⌈B^u⌉₊,?_⟩
  intro n
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) (hb n) u
  rw [mul_pow,← pow_mul,mul_comm n,pow_mul,he] at hh
  exact_mod_cast hh.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))

end Erdos749.Projection
