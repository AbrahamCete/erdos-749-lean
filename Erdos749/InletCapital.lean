import Erdos749.InletOpening

/-! Charges at a renewal: one extra factor 2^(e/4) is enough
for the affine transfer and both directions of historical sums. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}

variable {R C J : ℕ}

open Erdos749.Reed

def paid (e c C : ℕ) := 2^1032 * c ≤ 2^(e/2) ∧ 216*C+36 ≤ 2^(e/4)

lemma eventually_paid (c C : ℕ) : ∀ᶠ e in atTop, paid e c C := by
  refine eventually_atTop.2 ⟨4*(2^1032*c+216*C+36),fun e he => ?_⟩
  exact ⟨le_trans (by omega : 2^1032*c ≤ e/2) (Nat.lt_two_pow_self).le,
    le_trans (by omega : 216*C+36 ≤ e/4) (Nat.lt_two_pow_self).le⟩

lemma payable (h : Window e s) (hC : paid e c C) (hm : m ≤ s)
    (hn : amp e*n ≤ c*m) : n ≤ arcCap e := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos e)
  refine hn.trans ?_
  calc
    _ ≤ c*(2^1032*scale e) := Nat.mul_le_mul_left _ (hm.trans h.hi.le)
    _ = (2^1032*c)*scale e := by rw [← mul_assoc, mul_comm c]
    _ ≤ 2^(e/2)*scale e := Nat.mul_le_mul_right _ hC.1
    _ = 2^e*arcCap e := by
      unfold arcCap scale
      rw [← pow_add,← pow_add,show e/2+1002*e=e+(1001*e+e/2) by omega]

lemma total_price (hC : paid e c C) :
    6*(6*(6*(arcCap e*C)))+6*(3*arcCap e)+6*(3*arcCap e) ≤ budget e := by
  calc
    _ = (216*C+36)*arcCap e := by ring
    _ ≤ _ := Power.mul hC.2 (le_refl (2^(1001*e+e/2))) (show
      e/4 + (1001*e+e/2) ≤ 1001*e+3*e/4 by omega)

lemma Opening.clear (h : Opening e s P K m k) (t : Window e s) :
    2*before s e ≤ 2^(s-9) ∧ 2^(s-9) ≤ P*K := by
  have := t.spacing
  obtain ⟨_,_⟩ := t.comfort
  constructor
  · exact Power.mul (le_refl (2^1)) (le_refl (2^(s-32*amp e))) (show
      1+(s-32*amp e) ≤ s-9 by omega)
  · apply Nat.le_of_mul_le_mul_left _ (show (0:ℕ) < 512 by decide)
    rw [show (512:ℕ)=2^9 by decide, ← pow_add,show 9+(s-9)=s by omega]
    exact h.high

lemma Opening.compact (h : Opening e s P K m k) (t : Window e s)
    (hy : ∀ y ∈ Y, y < before s e)
    (hc : ∀ i, sumRep (↑Y) i ≤ budget e) :
    #Y ≤ hold m k (amp e) := by
  have ho := h.exact_scale
  have hs := t.spacing
  obtain ⟨_,_⟩ := t.comfort
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
  refine (absolute hy hc).trans ?_
  unfold hold
  rw [← pow_mul]
  exact Power.mul (Power.mul (le_refl (2^1)) (le_refl (2^(s-32*amp e))) le_rfl)
    (budget_fits t.start) (by omega)

end Erdos749.Inlet
