import Erdos749.FaultScale

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Fault
open Packets

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}
variable {A : Set ℕ}

lemma abundant_of_density (h : 0 < (A+A).lowerDensity) : Abundant A := by
  obtain ⟨b,hb⟩ := enough h
  intro r hr
  filter_upwards [hb,eventually_ge_atTop (b*r)] with n hn hu
  have he := (Nat.le_div_iff_mul_le hr).mpr hu
  exact (rich hn).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) he))

def constant (C : ℕ) := 4*2^depth C

lemma fits (h : constant C ≤ n) : (n/constant C+n/constant C+1)*2^depth C ≤ n := by
  have he := Nat.div_mul_le_self n (constant C)
  unfold constant at *
  rw [← mul_assoc,mul_comm (n/(4*2^depth C)),mul_assoc] at he
  rw [add_mul,add_mul,one_mul]
  omega

/-- At every large cutoff, any set achieving the subpower objective
must have linear-in-n excess alphabet bits somewhere, even allowing a
different additive tower at each cutoff. -/
theorem mandatory (h : Abundant A) (hc : ∀ t, sumRep A t ≤ C) :
    ∀ᶠ n in atTop, ∀ W : Tower (box A (4^n)),
      ∃ i, 2^i ≤ n ∧ 2^(n/constant C+(n-2^i)) < (labels W i).card := by
  filter_upwards [h (constant C) (by unfold constant;positivity),
    eventually_ge_atTop (constant C)] with n hn hu
  exact fun W => exposure (peak fun t _ => hc t) hn (fits hu) W

theorem mandatory_residues (h : Abundant A) (hc : ∀ t, sumRep A t ≤ C) :
    ∀ᶠ n in atTop, ∃ i, 2^i ≤ n ∧ 2^(n/constant C+(n-2^i)) <
      (residues (box A (4^n)) (n-2^i)).card :=
  (mandatory h hc).mono (fun _ hn => hn (low (box_range ..)))

/-- It is enough for the compression to occur along an unbounded
subsequence, even if the remaining lengths use arbitrary layouts. -/
theorem null (hc : ∀ t, sumRep A t ≤ C)
    (he : ∃ᶠ n in atTop, ∃ W : Tower (box A (4^n)), Compressed W (2^(n/constant C)) n) :
    (A+A).lowerDensity = 0 := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨n,⟨W,hw⟩,hn⟩ := (he.and_eventually (mandatory (abundant_of_density h) hc)).exists
    obtain ⟨i,hi,hu⟩ := hn W
    rw [pow_add] at hu
    exact hu.not_ge (hw i hi)
  apply lower_from_partial
  filter_upwards with n
  rw [partial_eq,preCount];positivity

theorem null_residues (hc : ∀ t, sumRep A t ≤ C)
    (he : ∃ᶠ n in atTop, Encoded (box A (4^n)) n (n/constant C)) :
    (A+A).lowerDensity = 0 :=
  null hc (he.mono (fun _ hn => ⟨low (box_range ..),hn⟩))

lemma extend_cap (hc : ∀ᶠ t in atTop, sumRep A t ≤ C) :
    ∃ B, ∀ t, sumRep A t ≤ B := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 hc
  refine ⟨max C ((range T).sup (sumRep A)),fun t => ?_⟩
  rcases t.lt_or_ge T with h|h
  · exact le_max_of_le_right (le_sup (mem_range.mpr h))
  exact le_max_of_le_left (hT t h)

def LowMemory (A : Set ℕ) :=
  ∀ r : ℕ, 0 < r → ∃ᶠ n in atTop,
    ∃ W : Tower (box A (4^n)), Compressed W (2^(n/r)) n

theorem no_tail (hc : ∀ᶠ t in atTop, sumRep A t ≤ C) (he : LowMemory A) :
    (A+A).lowerDensity = 0 ∧ ¬Abundant A := by
  obtain ⟨B,hB⟩ := extend_cap hc
  have hh := he (constant B) (by unfold constant;positivity)
  refine ⟨null hB hh,fun h => ?_⟩
  obtain ⟨n,⟨W,hw⟩,hn⟩ := (hh.and_eventually (mandatory h hB)).exists
  obtain ⟨i,hi,hu⟩ := hn W
  rw [pow_add] at hu
  exact hu.not_ge (hw i hi)

end Erdos749.Fault
