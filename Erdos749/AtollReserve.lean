import Erdos749.AtollDrift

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

variable {P : Finset ℕ} (e : Register t n)
def cost (u : Fin n → ℕ) := ∑ i, weight e i * u i

lemma budgeted (ht : 0 < t) (hd : ∀ p ∈ P, p ∣ t) (h : Large k P)
    (hl : (r:ℝ) ≤ mass P) (hu : mass P ≤ r+1) (hr : 16*k^2+2 ≤ r)
    (u : Fin n → ℕ) (he : ∀ i, u i ≤ count e P i-r ∨ u i ≤ r-count e P i) :
    4*k*cost e u ≤ t*r := by
  let c i := (count e P i:ℝ)
  have hh (i : Fin n) : 8*(k:ℝ)*u i ≤ (c i-r)^2 + 16*(k:ℝ)^2 := by
    have hu : (u i:ℝ) ≤ c i-r ∨ (u i:ℝ) ≤ r-c i := by
      by_cases hg : count e P i ≥ r
      · left;exact le_sub_iff_add_le.mpr (by unfold c;exact_mod_cast (show u i+r ≤ count e P i by
          specialize he i;omega))
      · right;exact le_sub_iff_add_le.mpr (by unfold c;exact_mod_cast (show u i+count e P i ≤ r by
          specialize he i;omega))
    rcases hu with hu|hu
    · nlinarith [sq_nonneg (c i-r-4*(k:ℝ))]
    · nlinarith [sq_nonneg (c i-r+4*(k:ℝ))]
  have hh' : 8*(k:ℝ)*cost e u ≤ average e (fun i => (c i-r)^2) + t*(16*(k:ℝ)^2) := by
    rw [cost,Nat.cast_sum,average,mul_sum,←total e ht,sum_mul,←sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [Nat.cast_mul,mul_left_comm,←mul_add]
    exact mul_le_mul_of_nonneg_left (hh i) (Nat.cast_nonneg _)
  have hv : average e (fun i => (c i-r)^2) ≤ t*((r:ℝ)+2) := variance e ht hd h hl hu
  have hr' : 16*(k:ℝ)^2+2 ≤ r := by exact_mod_cast hr
  have hg : 4*(k:ℝ)*cost e u ≤ (t:ℝ)*r := by
    linarith [mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg (α := ℝ) t)]
  exact_mod_cast hg

lemma both (ht : 0 < t) (hd : ∀ p ∈ P, p ∣ t) (h : Large k P)
    (hl : (r:ℝ) ≤ mass P) (hu : mass P ≤ r+1) (hr : 16*k^2+2 ≤ r) :
    4*k*cost e (fun i => r-count e P i) ≤ t*r ∧
    4*k*cost e (fun i => count e P i-r) ≤ t*r :=
  ⟨budgeted e ht hd h hl hu hr _ (fun _ => Or.inr le_rfl),
    budgeted e ht hd h hl hu hr _ (fun _ => Or.inl le_rfl)⟩

end Erdos749.Atoll
