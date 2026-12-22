import Mathlib.NumberTheory.SumPrimeReciprocals
import Erdos749.ReefWeather

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Atoll
open Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

def mass (P : Finset ℕ) := ∑ p ∈ P, 1/(p:ℝ)
def Large (k : ℕ) (P : Finset ℕ) := ∀ p ∈ P, Nat.Prime p ∧ k ≤ p

theorem reach (k r : ℕ) : ∃ P, Large k P ∧ (r:ℝ)/2 ≤ mass P := by
  induction r generalizing k with
  | zero => exact ⟨∅,by simp [Large],by simp [mass]⟩
  | succ r ih =>
    let N := (4^(k.primesBelow.card + 1)).succ
    let T := N.primesBelow \ k.primesBelow
    obtain ⟨P,hP,h⟩ := ih (N+k)
    have hd : Disjoint T P := by
      rw [disjoint_left]
      exact fun p hp hp' => (not_lt.mpr ((Nat.le_add_right ..).trans (hP _ hp').2))
        (Nat.mem_primesBelow.mp (mem_sdiff.mp hp).1).1
    refine ⟨T ∪ P,?_,?_⟩
    · intro p hp
      rcases mem_union.mp hp with hp|hp
      · obtain ⟨hu,hl⟩ := mem_sdiff.mp hp
        have hh := Nat.prime_of_mem_primesBelow hu
        exact ⟨hh,le_of_not_gt fun h => hl (Nat.mem_primesBelow.mpr ⟨h,hh⟩)⟩
      · specialize hP p hp
        exact ⟨hP.1,(Nat.le_add_left ..).trans hP.2⟩
    · rw [mass,sum_union hd,Nat.cast_succ]
      change _ ≤ mass T + mass P
      have hh : 1/2 ≤ mass T := one_half_le_sum_primes_ge_one_div k
      linarith

theorem budget (k r : ℕ) : ∃ P, Large k P ∧ (r:ℝ) ≤ mass P ∧ mass P ≤ r+1 := by
  obtain ⟨P,h,hp⟩ := reach k (2*r)
  have hh : (r:ℝ) ≤ mass P := by push_cast at hp;linarith
  clear hp
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases hm : mass P ≤ r+1
    · exact ⟨P,h,hh,hm⟩
    rcases P.eq_empty_or_nonempty with rfl|⟨p,hp⟩
    · simp [mass] at hm
      linarith
    have hu : 1 ≤ (p:ℝ) := by exact_mod_cast (h _ hp).1.one_le
    have he : 1/(p:ℝ) ≤ 1 := (div_le_iff₀ (by linarith : 0 < (p:ℝ))).mpr (by linarith)
    apply ih _ (erase_ssubset hp) (fun _ hx => h _ (mem_erase.mp hx).2)
    rw [mass,← add_sum_erase _ _ hp] at hm
    rw [mass];linarith

end Erdos749.Atoll
