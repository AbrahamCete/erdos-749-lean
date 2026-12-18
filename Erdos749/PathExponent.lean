import Erdos749.PathGrowth

open Finset Real Filter Module Erdos749.Packets Erdos749.Projection AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Affine

variable {p a b k u r D R H N : ℕ} {S T : Finset ℕ} {θ ε ρ : ℝ}

variable {F G X : Finset ℕ} {m t : ℚ} {M E : ℝ}

variable {Z : ℕ → Finset ℕ} {n : ℕ} {U V : Finset Line}

variable {σ β B : ℝ} {d : ℕ}

/-!
Uniform finite growth bound. The constant depends only on the base,
cap, number of maps and desired overhead rate. It does not depend on
the actual maps, including their coefficients, or the error budget.
-/

theorem improves (p R k : ℕ) (ht : 1 < θ) :
    ∃ β : ℝ, 1 ≤ β ∧ β < θ ∧ ∀ᶠ n in atTop,
      ∀ {Z : ℕ → Finset ℕ} {B : ℝ}, History Z p R B θ n →
        ∀ F ⊆ Z n, Cap F k → (F.card:ℝ) ≤ B*β^n := by
  induction k with
  | zero =>
    refine ⟨1,le_rfl,ht,Eventually.of_forall ?_⟩
    intro n Z B h F _ hc
    rw [one_pow,mul_one]
    exact (show (F.card:ℝ) ≤ 1 by exact_mod_cast cap_one hc).trans h.bound
  | succ k ih =>
    obtain ⟨β,hb,hβ,hi⟩ := ih
    let σ := √θ
    have hs : 1 < σ := square_root_growth ht
    have hst : σ^2 = θ := sq_sqrt (by linarith)
    obtain ⟨d,hd,hgap⟩ := choose_stride R hs hb hβ
    obtain ⟨u,hu⟩ := choose_height p d
    obtain ⟨η,hη,hη',he⟩ := absorb_window hd hs (show σ ≤ θ by nlinarith)
    obtain ⟨l,hl⟩ := eventually_atTop.mp (eventually_admissible R u hs)
    refine ⟨η,hη,hη',?_⟩
    filter_upwards [hi,he,eventually_ge_atTop d,eventually_ge_atTop (l*d)]
      with n h hn' hn h₁ Z B hz F hf hc
    have h₂ : l ≤ n/d := (Nat.le_div_iff_mul_le hd).mpr h₁
    have h₃ := history_gap hs hb hβ hgap (Nat.mul_div_le n d)
    have h₄ (G) (hg : G ⊆ F) (hc' : Cap G k) := h hz G (hg.trans hf) hc'
    exact (path_reduction hz (Nat.div_pos hn hd) (Nat.div_le_self _ _)
      (hl (n/d) h₂) (hu n hn hd) hb hf hc h₄ hs).trans
      (combine_rates hz.bound hs hst (Nat.div_le_self _ _) h₃ hn')

theorem finite_growth (R k : ℕ) (hp : 1 < p) (ht : 1 < θ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (Z : ℕ → Finset ℕ) (n : ℕ) (E : ℝ), 1 ≤ E →
      (∀ i ≤ n, Z i ⊆ range (p^i)) → (∀ i ≤ n, Cap (Z i) k) →
      (∀ j < n, Cover Z R E j) → ((Z n).card:ℝ) ≤ K*E*θ^n := by
  obtain ⟨β,hb,hβ,hh⟩ := improves p R k ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  have hb' : (1:ℝ) ≤ (p:ℝ)^N := one_le_pow₀ hp'.le
  refine ⟨(p:ℝ)^N,hb',?_⟩
  intro Z n E he hz hc hs
  have hB := he.trans (le_mul_of_one_le_left (by linarith : 0 ≤ E) hb')
  have hB' : 0 ≤ (p:ℝ)^N*E := by linarith
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : N ≤ n
    · have h : History Z p R ((p:ℝ)^N*E) θ n := by
        refine ⟨hB,fun i hi => (hz i hi).trans
          (range_mono (Nat.pow_le_pow_right (by omega) hi)),?_,?_⟩
        · intro i hi
          exact ih i hi (fun j hj => hz j (by omega)) (fun j hj => hc j (by omega))
            (fun j hj => hs j (by omega))
        · exact fun j hj => (hs j hj).mono (le_mul_of_one_le_left (by linarith) hb')
      exact (hN n hn h _ Subset.rfl (hc _ le_rfl)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hβ.le _) hB')
    · have hl : (Z n).card ≤ p^n := (card_le_card (hz n le_rfl)).trans_eq (card_range _)
      refine (show ((Z n).card:ℝ) ≤ (p:ℝ)^n by exact_mod_cast hl).trans ?_
      exact (pow_le_pow_right₀ hp'.le (by omega : n ≤ N)).trans
        ((le_mul_of_one_le_right (by positivity) he).trans
          (le_mul_of_one_le_right hB' (one_le_pow₀ ht.le)))

end Erdos749.Affine
