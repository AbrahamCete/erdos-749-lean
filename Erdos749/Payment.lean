import Erdos749.Truncation

open Finset MeasureTheory Real Filter AdditiveCombinatorics
open scoped Pointwise Classical
noncomputable section
namespace Erdos749

/-!
A hit earns 4g units; a multiplicity strictly between 2 and 2g
earns an additional positive amount. For g = 3 a fourfold sum earns 16.
-/

def exceptional (A : Set ℕ) (s : ℕ) : ℝ := if ∃ a ∈ A, a+a = s then 1 else 0

lemma exceptional_nn (A : Set ℕ) (s : ℕ) : 0 ≤ exceptional A s := by
  unfold exceptional
  split <;> norm_num

def beta (g : ℕ) : ℝ := 2*g + (2:ℝ)
def charge (b r : ℝ) := b*r - r^2
def payment (g k : ℕ) : ℝ :=
  if k = 0 then 0 else max (4*(g:ℝ)) (charge (beta g) k)

def logPayment (A : Set ℕ) (g N : ℕ) :=
  ∑ s ∈ range N, payment g (sumRep A s) / den s

lemma beta_ge {g : ℕ} (hg : 1 ≤ g) : 4 ≤ beta g := by
  have : (1:ℝ) ≤ g := by exact_mod_cast hg
  unfold beta
  linarith

lemma payment_nn (g k : ℕ) : 0 ≤ payment g k := by
  unfold payment
  split
  · exact le_rfl
  · exact le_max_of_le_left (by positivity)

lemma payment_ge {g k : ℕ} (hk : 0 < k) : 4*(g:ℝ) ≤ payment g k := by
  rw [payment, ite_eq_right hk.ne']
  exact le_max_left _ _

lemma payment_good {A : Set ℕ} {s g : ℕ} (h : sumRep A s ≤ 2*g+1) :
    payment g (sumRep A s) ≤ charge (beta g) (sumRep A s) + 4*(g:ℝ) * exceptional A s := by
  have h₀ : 0 ≤ 4*(g:ℝ) * exceptional A s :=
    mul_nonneg (by positivity) (exceptional_nn _ _)
  rw [payment]
  split
  next hz =>
    rw [hz]
    simpa [charge] using h₀
  next hn =>
    refine max_le ?_ (le_add_of_nonneg_right h₀)
    rw [exceptional]
    split
    · have h₁ : (sumRep A s:ℝ) ≤ 2*(g:ℝ)+1 := by exact_mod_cast h
      unfold charge beta
      nlinarith [(Nat.cast_nonneg (α := ℝ) (sumRep A s))]
    next ha =>
      push Not at ha
      obtain ⟨j,hj⟩ := even_away ha
      have h₁ : (sumRep A s:ℝ) ≤ 2*(g:ℝ) := by
        exact_mod_cast (show sumRep A s ≤ 2*g by omega)
      have h₂ : (2:ℝ) ≤ sumRep A s := by exact_mod_cast (show 2 ≤ sumRep A s by omega)
      unfold charge beta
      nlinarith

end Erdos749
