import Erdos749.ProductLoss

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Multiplicative

variable {F G : Finset ℕ} {C H L : ℕ}

/-!
Adaptive (not necessarily Cartesian) product constructions. Descendants
may depend on every previous label and maps need not be injective. The
height budget is common at a single branching, not across the tree.
-/

/-- A depth-m multiplicative cover of height H. At each internal node
one chooses a capped label set in [0,U] with U ≥ 2. Child covers have
height at most H/U. Maps may arbitrarily decrease product values.
At a leaf the whole output is a capped set. -/
inductive Tree (C : ℕ) : ℕ → ℕ → Finset ℕ → Prop where
  | leaf {H : ℕ} {F : Finset ℕ} (ht : ∀ x ∈ F, x ≤ H)
      (hc : ∀ n, ways F F n ≤ C) : Tree C 0 H F
  | step {m H U : ℕ} {F D : Finset ℕ} {B : ℕ → ℕ} {G : ℕ → Finset ℕ}
      {f : ℕ → ℕ → ℕ} (hu : 2 ≤ U) (hd : ∀ x ∈ D, x ≤ U)
      (hc : ∀ n, ways D D n ≤ C)
      (hb : ∀ x ∈ D, U * B x ≤ H) (hg : ∀ x ∈ D, Tree C m (B x) (G x))
      (hf : ∀ x ∈ D, ∀ y ∈ G x, f x y ≤ x*y)
      (ha : F ⊆ D.biUnion (fun x => (G x).image (f x))) :
      Tree C (m+1) H F

lemma power_map {f : ℕ → ℕ} {x : ℕ} (h : ∀ y ∈ G, f y ≤ x*y) (q : ℕ) :
    power (G.image f) q ≤ x^q*power G q := by
  refine (sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)).trans ?_
  rw [power,mul_sum]
  exact sum_le_sum fun y hy => by rw [← mul_pow]; exact Nat.pow_le_pow_left (h y hy) _

lemma leaf_bound (ht : ∀ x ∈ F, x ≤ H) (hc : ∀ n, ways F F n ≤ C)
    {q : ℕ} (hq : 4*C ≤ q) (qp : 0 < q) :
    (power F q)^2 ≤ H^(2*q+1) := by
  by_cases hh : 2 ≤ H
  · have := power_save hh ht hc hq
    omega
  have he : F ⊆ range (H+1) := fun x hx => mem_range.mpr (Nat.lt_succ_of_le (ht x hx))
  refine (Nat.pow_le_pow_left (sum_le_sum_of_subset he) 2).trans ?_
  interval_cases H <;> simp [sum_range_succ,zero_pow qp.ne']

end Erdos749.Multiplicative
