import Erdos749.InletTrough

/-! The other end of the range of ordinary prefix densities. -/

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

lemma complements (A : Set ℕ) (n : ℕ) :
    n ≤ #(Erdos749.box (A+A) n) + #(misses A 0 n) := by
  have hh : range n ⊆ Erdos749.box (A+A) n ∪ misses A 0 n := by
    intro x hx
    by_cases h : x ∈ A+A
    · exact mem_union.mpr (Or.inl (mem_box.mpr ⟨mem_range.mp hx,h⟩))
    · exact mem_union.mpr (Or.inr (missed.mpr ⟨Nat.zero_le _,mem_range.mp hx,h⟩))
  exact (card_range n).symm.le.trans ((card_le_card hh).trans (card_union_le ..))

lemma density_high {ε : ℝ} (hε : 0 < ε) (hk : 65537/ε < (k:ℝ)) (ht : 0 < t)
    (hh : #(misses A 0 t)*k ≤ 65537*t) :
    1-ε ≤ (A+A).partialDensity Set.univ t := by
  have hl : (t:ℝ) ≤ preCount (A+A) t + #(misses A 0 t) := by
    unfold preCount
    exact_mod_cast complements A t
  have hc : (#(misses A 0 t):ℝ)*k ≤ 65537*t := by exact_mod_cast hh
  have hr := (div_lt_iff₀ hε).mp hk
  rw [partial_eq,le_div_iff₀ (by positivity)]
  nlinarith only [hl,mul_le_mul_of_nonneg_right hr.le
    (Nat.cast_nonneg (α:=ℝ) #(misses A 0 t)),mul_le_mul_of_nonneg_right hc hε.le]

lemma Run.upper (h : Run S Z) : (stream Z + stream Z).upperDensity = 1 := by
  apply le_antisymm
  · exact limsup_le_of_le (isCoboundedUnder_le_of_le atTop (partial_nonneg _))
      (Eventually.of_forall (partial_le_one _))
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt (65537/ε)
  rw [← sub_le_iff_le_add]
  apply le_limsup_of_frequently_le _ (isBoundedUnder_of_eventually_le
    (Eventually.of_forall (partial_le_one _)))
  apply frequently_atTop.mpr
  intro n
  obtain ⟨i,hi,ha⟩ := h.wait n k
  let e := epoch (S i)
  have he : amp e < span e := by
    have hh := (h.live i).comfort
    unfold span e
    omega
  let u := 2^(S i+amp e)
  have hu : u < endAt (S i) e :=
    Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (Nat.add_lt_add_left he _)
  have hn : n ≤ u := (show n ≤ S i+amp e by omega).trans Nat.lt_two_pow_self.le
  exact ⟨u,hn,density_high hε hk (Nat.two_pow_pos _) ((Nat.mul_le_mul_left _ ha).trans
    ((h.near i).full le_rfl hu))⟩

/-- A single ordinary sumset. The prefix peak has a strict logarithmic
power saving at every scale. Up to bit N, only O(N^(1/1002)) bit
positions contain *any* prefix missing more than O(n^(-1/1002)).
There are genuine dips, so this is not a lower-density result. -/
theorem runs : ∃ A : Set ℕ,
    (∀ᶠ N in atTop, ∀ t ≤ N, (sumRep A t)^4008 ≤ (Nat.log 2 N)^4007) ∧
    (∀ᶠ N in atTop, #(eclipses A N)^1002 ≤ (2^1047)^1002*N) ∧
    (A+A).upperDensity = 1 ∧ (A+A).lowerDensity = 0 := by
  obtain ⟨_,Z,h⟩ := perpetual
  exact ⟨stream Z,h.bound,h.sparse,h.upper,h.lower⟩

end Erdos749.Inlet
