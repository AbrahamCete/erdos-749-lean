import Erdos749.ProductTree

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Multiplicative

variable {F G : Finset ℕ} {C H L : ℕ}

/-!
Power saving down the tree by comparing with the heaviest child at
each node. This needs no distribution assumption on child heights.
-/

theorem power_cover {ι : Type} {D : Finset ι} {G : ι → Finset ℕ}
    (ha : F ⊆ D.biUnion G) (q : ℕ) :
    power F q ≤ ∑ x ∈ D, power (G x) q := by
  refine (sum_le_sum_of_subset ha).trans ?_
  clear ha
  induction D using Finset.induction_on with
  | empty => simp
  | @insert x D h ih =>
    rw [biUnion_insert,sum_insert h]
    refine LE.le.trans ?_ (Nat.add_le_add_left ih _)
    exact (Nat.le_add_right _ _).trans_eq sum_union_inter

variable {m q : ℕ}

theorem Tree.power_save (h : Tree C m H F) (hq : 4*C ≤ q) (qp : 0 < q) :
    4^m*(power F q)^2 ≤ 3^m*H^(2*q+1) := by
  induction h with
  | leaf ht hc => simpa using leaf_bound ht hc hq qp
  | @step m H U F D B G f hu hd hc hb hg hf ha ih =>
    by_cases hn : D.Nonempty
    · obtain ⟨x,hx,hx'⟩ := D.exists_max_image (fun x => power (G x) q) hn
      have hh : power F q ≤ power D q*power (G x) q := by
        refine (power_cover ha q).trans ?_
        rw [power,sum_mul]
        exact sum_le_sum fun y hy => (power_map (hf y hy) q).trans
          (Nat.mul_le_mul_left _ (hx' y hy))
      calc
        _ ≤ 4^(m+1)*(power D q*power (G x) q)^2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _)
        _ = 4*(power D q)^2*(4^m*(power (G x) q)^2) := by rw [pow_succ]; ring
        _ ≤ 3*U^(2*q+1)*(3^m*(B x)^(2*q+1)) :=
          Nat.mul_le_mul (Multiplicative.power_save hu hd hc hq) (ih x hx)
        _ = 3^(m+1)*(U*B x)^(2*q+1) := by rw [pow_succ 3,mul_pow U]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hb x hx) _)
    · have he := power_cover ha q
      simp [not_nonempty_iff_eq_empty.mp hn] at he
      simp [he]

end Erdos749.Multiplicative
