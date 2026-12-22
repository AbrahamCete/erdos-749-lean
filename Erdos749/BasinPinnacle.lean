import Erdos749.BasinSurge

/-! A density-one ordinary sumset and a strict logarithmic power
saving on all but a sparse set of entire dyadic shells. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Basin
open Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}
variable {R C J : ℕ}

open Erdos749.Reed

variable {S : ℕ → ℕ} {Z : ℕ → Finset ℕ} {A : Set ℕ}

variable (h : Route S Z c)


def pinnacle (A : Set ℕ) (n : ℕ) := (Ico (2^n) (2^(n+1))).sup (sumRep A)

lemma summit (A : Set ℕ) (n : ℕ) :
    ∃ t, 2^n ≤ t ∧ t < 2^(n+1) ∧ pinnacle A n = sumRep A t := by
  have hn : (Ico (2^n) (2^(n+1)) : Finset ℕ).Nonempty :=
    nonempty_Ico.mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  obtain ⟨t,ht,he⟩ := Finset.exists_mem_eq_sup _ hn (sumRep A)
  exact ⟨t,(mem_Ico.mp ht).1,(mem_Ico.mp ht).2,he⟩

set_option exponentiation.threshold 4096 in
lemma rough_iff : rough A n ↔ n^4007 < (pinnacle A n)^4008 := by
  constructor
  · rintro ⟨t,hl,hu,ht⟩
    exact ht.trans_le (Nat.pow_le_pow_left (le_sup (s:=Ico (2^n) (2^(n+1)))
      (f:=sumRep A) (mem_Ico.mpr ⟨hl,hu⟩)) _)
  · intro hn
    obtain ⟨t,hl,hu,he⟩ := summit A n
    exact ⟨t,hl,hu,by rwa [← he]⟩

include h in
lemma Route.below (hn : S 0 ≤ n) (hj : j < n) : pinnacle (stream Z) j ≤ n := by
  obtain ⟨i,hl,hu⟩ := h.sectionAt (t:=2^n) (Nat.pow_le_pow_right (by decide)
    ((Nat.sub_le ..).trans hn))
  apply Finset.sup_le
  intro t ht
  have ht' := (mem_Ico.mp ht).2.trans_le (Nat.pow_le_pow_right (by decide) hj)
  have he := (h.rep (i+1) (ht'.trans hu)).trans ((h.stages i).global t)
  have hm := (h.live i).measure hl
  rw [Nat.log_pow (by decide : 1 < (2:ℕ))] at hm
  exact he.trans hm

/-- Up to 2^N, the strong budget has at most O(N^(1/1002))
exceptional dyadic shells, each counted even for a single violation.
The ordinary lower density is one, with a quantitative prefix error. -/
theorem basin : ∃ (A : Set ℕ) (C : ℕ),
    (A+A).lowerDensity = 1 ∧
    (∀ᶠ t in atTop, Nat.log 2 t * #(misses A 0 t)^1002 ≤ (2^20*t)^1002) ∧
    (∀ᶠ N in atTop, ∀ t ≤ N,
      sumRep A t * Nat.log 2 (Nat.log 2 N) ≤ C*Nat.log 2 N) ∧
    (∀ᶠ n in atTop, #(surges A n)^1002 ≤ (2^1047)^1002*n) := by
  obtain ⟨_,Z,c,h⟩ := ongoing
  exact ⟨stream Z,1003*cost c,h.complete,h.deficit,h.global,h.sparse⟩

end Erdos749.Basin
