import Erdos749.InletSparsePower
import Erdos749.Threshold

/-! The restart gap is real. This construction approaches density
one repeatedly but has ordinary lower density zero. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}

variable {R C J : ℕ}

open Erdos749.Reed

variable {S : ℕ → ℕ} {Z : ℕ → Finset ℕ} {A : Set ℕ}

lemma partial_nonneg (A : Set ℕ) (n : ℕ) : 0 ≤ A.partialDensity Set.univ n := by
  rw [partial_eq,preCount]
  positivity

lemma Run.shadow (h : Run S Z) (i : ℕ) :
    #(Erdos749.box (stream Z + stream Z) (2^(S i-9))) * amp (epoch (S i)) ≤
      2^(S i-9) := by
  let s := S i
  let e := epoch s
  have hh : Erdos749.box (stream Z + stream Z) (2^(s-9)) ⊆ range (2*before s e) := by
    intro x hx
    obtain ⟨hl,hm⟩ := mem_box.mp hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Set.mem_add.mp hm
    have hy' : y < before s e := h.old i y ((h.settled i (by omega : y < 2^(s-9))).mp hy)
    have hz' : z < before s e := h.old i z ((h.settled i (by omega : z < 2^(s-9))).mp hz)
    exact mem_range.mpr (by omega)
  apply (Nat.mul_le_mul_right _ ((card_le_card hh).trans_eq (card_range _))).trans
  have hw : Window e s := h.live i
  have := hw.spacing
  obtain ⟨_,_⟩ := hw.comfort
  have := amp_big hw.start
  exact Power.mul (Power.mul (le_refl (2^1)) (le_refl (2^(s-32*amp e))) le_rfl)
    (le_refl (2^e)) (show (1+(s-32*amp e))+e ≤ s-9 by omega)

lemma Run.wait (h : Run S Z) (n k : ℕ) :
    ∃ i, n ≤ S i - 9 ∧ k ≤ amp (epoch (S i)) := by
  let i := n+9+threshold k
  have hh : n+9+threshold k ≤ S i := h.ordered.id_le _
  exact ⟨i,by omega,(threshold_le (show threshold k ≤ S i by
    omega)).trans Nat.lt_two_pow_self.le⟩

lemma Run.lower (h : Run S Z) : (stream Z + stream Z).lowerDensity = 0 := by
  apply le_antisymm _ (lower_from_partial (Eventually.of_forall (partial_nonneg _)))
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  rw [zero_add]
  apply liminf_le_of_frequently_le _ (isBoundedUnder_of_eventually_ge
    (Eventually.of_forall (partial_nonneg _)))
  apply frequently_atTop.mpr
  intro n
  obtain ⟨i,hi,ha⟩ := h.wait n k
  let u := 2^(S i-9)
  refine ⟨u,hi.trans Nat.lt_two_pow_self.le,?_⟩
  have hp : (0:ℝ) < u := Nat.cast_pos.mpr (Nat.two_pow_pos _)
  have hc : preCount (stream Z+stream Z) u * k ≤ (u:ℝ) := by
    unfold preCount
    exact_mod_cast (Nat.mul_le_mul_left _ ha).trans (h.shadow i)
  rw [partial_eq,div_le_iff₀ hp]
  have hr := (div_lt_iff₀ hε).mp hk
  nlinarith only [mul_le_mul_of_nonneg_right hr.le (preCount_nn (stream Z+stream Z) u),
    mul_le_mul_of_nonneg_right hc hε.le]

end Erdos749.Inlet
