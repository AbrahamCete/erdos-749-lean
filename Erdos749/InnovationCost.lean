import Erdos749.PathExponent

open Finset Real Filter Module Erdos749.Packets Erdos749.Projection AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Affine

variable {p a b k u r D R H N : ℕ} {S T : Finset ℕ} {θ ε ρ : ℝ}

variable {F G X : Finset ℕ} {m t : ℚ} {M E : ℝ}

variable {Z : ℕ → Finset ℕ} {n : ℕ} {U V : Finset Line}

variable {σ β B : ℝ} {d : ℕ}

/-!
The innovation cost counts the minimum number of points left outside
R real affine images of the preceding level. At level zero, charge the
whole set. This cost records what any such recursion has to supply.
-/

lemma has_cost (Z : ℕ → Finset ℕ) (R j : ℕ) :
    ∃ b : ℕ, ∃ D : Finset RealLine, D.card ≤ R ∧
      (misses (Z (j+1)) (Z j) D).card = b :=
  ⟨_,∅,by simp,rfl⟩

def innovation (Z : ℕ → Finset ℕ) (R : ℕ) : ℕ → ℕ
  | 0 => (Z 0).card
  | j+1 => Nat.find (has_cost Z R j)

lemma best_cover (Z : ℕ → Finset ℕ) (R j : ℕ) :
    ∃ D : Finset RealLine, D.card ≤ R ∧
      (misses (Z (j+1)) (Z j) D).card = innovation Z R (j+1) :=
  Nat.find_spec (has_cost Z R j)

lemma innovation_le {D : Finset RealLine} (hd : D.card ≤ R) :
    innovation Z R (n+1) ≤ (misses (Z (n+1)) (Z n) D).card :=
  Nat.find_min' (has_cost Z R n) ⟨D,hd,rfl⟩

lemma innovation_size (Z : ℕ → Finset ℕ) (R n : ℕ) : innovation Z R n ≤ (Z n).card := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    obtain ⟨D,_,hd⟩ := best_cover Z R n
    rw [← hd]
    exact card_le_card (filter_subset _ _)

lemma innovation_cover (h : (innovation Z R (n+1):ℝ) ≤ E) : Cover Z R E n := by
  obtain ⟨D,hd,hm⟩ := best_cover Z R n
  exact real_cover D hd (by rw [hm]; exact h)

def peak (Z : ℕ → Finset ℕ) (R n : ℕ) :=
  (range (n+1)).sup (innovation Z R)

/-- Uniform subexponential comparison of a whole level with the largest
one-step innovation so far. The affine maps are unrestricted. -/
theorem finite_peak (R k : ℕ) (hp : 1 < p) (ht : 1 < θ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (Z : ℕ → Finset ℕ) (n : ℕ),
      (∀ i ≤ n, Z i ⊆ range (p^i)) → (∀ i ≤ n, Cap (Z i) k) →
      ((Z n).card:ℝ) ≤ K*(1+peak Z R n)*θ^n := by
  obtain ⟨K,hK,hh⟩ := finite_growth R k hp ht
  refine ⟨K,hK,?_⟩
  intro Z n hz hc
  apply hh _ _ _ (by simp) hz hc
  intro i hi
  have he : innovation Z R (i+1) ≤ peak Z R n :=
    le_sup (f := innovation Z R) (mem_range.mpr (by omega))
  exact innovation_cover ((Nat.cast_le.mpr he).trans (le_add_of_nonneg_left (by norm_num)))

end Erdos749.Affine
