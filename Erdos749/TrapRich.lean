import Erdos749.TrapPeaks

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

open Packets.Clusters

variable {h K : ℕ} {f φ : ℕ → ℕ}

/-!
A uniform test independent of the candidate B. Positive lower
density forces mixed peaks at least sqrt(log₂ n)/32 infinitely often.
-/

lemma rich (hb : 0 < (B+B).lowerDensity) :
    ∀ᶠ L in atTop, floorSize L < (window B 0 (width L)).card := by
  let δ := (B+B).lowerDensity / 2
  have hd : 0 < δ := half_pos hb
  have ha : Tendsto width atTop atTop := by
    refine tendsto_atTop_mono (f := fun L : ℕ => 2^L) (fun L => wide_enough L) ?_
    exact tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hc := ha.eventually (density_margin (half_lt_self hb))
  have hl := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually_gt_atTop
    (1/δ)
  filter_upwards [hc,hl] with L hc hl
  have ht : (2:ℝ)^L * (floorSize L:ℝ)^2 ≤ (width L:ℝ) := by
    exact_mod_cast (show 2^L*(floorSize L)^2 ≤ width L by
      unfold floorSize width
      rw [← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega))
  have he : δ * (width L:ℝ) ≤ preCount (B+B) (width L) := hc
  rw [window_zero]
  by_contra! h
  have hh : preCount B (width L) ≤ (floorSize L:ℝ) := by unfold preCount; exact_mod_cast h
  have hw : (0:ℝ) < floorSize L := by unfold floorSize; positivity
  have hu : (1:ℝ) < 2^L*δ := (div_lt_iff₀ hd).mp hl
  have hx := (mul_le_mul_of_nonneg_left ht hd.le).trans (he.trans
    ((sumset_upper B (width L)).trans (pow_le_pow_left₀ (preCount_nn _ _) hh _)))
  exact (not_lt_of_ge hx) (by
    linarith only [mul_lt_mul_of_pos_right hu (sq_pos_of_pos hw)])

def signal (D B : Set ℕ) :=
  ∃ᶠ n in atTop, n < 2^(1024*(mixed D B n)^2)

lemma signal_of_push (h : ∃ᶠ L in atTop, push D L)
    (hb : ∀ᶠ L in atTop, floorSize L < (window B 0 (width L)).card) : signal D B := by
  apply frequently_atTop.mpr
  intro i
  obtain ⟨L,hL,hb,hi⟩ := (h.and_eventually (hb.and (eventually_ge_atTop i))).exists
  obtain ⟨n,h₁,h₂,h₃⟩ := hL B 0 hb
  rw [zero_add] at h₁ h₂
  exact ⟨n,hi.trans (Nat.lt_two_pow_self.le.trans h₁),h₂.trans_le
    (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : L ≤ mixed D B n) _)))⟩

/-- All three conclusions concern the same D: prescribed near-full
clusters, universal peaks against any lower-density candidate, and
arbitrarily long uniform logarithmic growth valleys for all companions.
There is no cap hypothesis on the candidate being tested. -/
theorem simultaneous (hh : 0 < h) {ε : ℝ} (he : 0 < ε) (φ : ℕ → ℕ) :
    ∃ D : Set ℕ, (∀ n, sumRep D n ≤ 144*(64*⌈372/ε⌉₊+20)*(2*h+4) + 48) ∧
      (∃ᶠ X in atTop, ∀ i < h, 1-ε ≤ (D+D).partialDensity Set.univ (X*slowRatio X^i)) ∧
      (∀ B : Set ℕ, 0 < (B+B).lowerDensity →
        ∃ᶠ n in atTop, n < 2^(1024*(mixed D B n)^2)) ∧
      (∀ B : Set ℕ, (∃ k, compatible D B k) → (B+B).lowerDensity = 0) ∧
      (D+D).lowerDensity = 0 ∧ desired φ D := by
  obtain ⟨D,h₁,h₂,h₃,h₄⟩ := valleys hh he φ
  have hz : desired φ D := h₄
  have hd : compatible D D (144*(64*⌈372/ε⌉₊+20)*(2*h+4) + 48) := by
    intro n
    rw [self]
    exact h₁ n
  exact ⟨D,h₁,h₂,fun _ hb => signal_of_push h₃ (rich hb),
    fun _ hb => hz.zero hb.choose_spec,hz.zero hd,hz⟩

end Erdos749.Trap
