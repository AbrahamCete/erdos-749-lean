import Erdos749.InletBins

/-! A finite second moment. Only the diagonal is charged in full. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}

variable [Fact P.Prime] [NeZero K] {a : ZMod P × ZMod P}

def census (K : ℕ) [NeZero K] (Y : Finset ℕ) (a : ZMod P × ZMod P) :=
  ∑ r : ZMod K, #(tray Y a r)^2

lemma census_card (K : ℕ) [NeZero K] (Y : Finset ℕ) (a : ZMod P × ZMod P) :
    census K Y a = ∑ x ∈ Y, ∑ y ∈ Y, if hash K a x = hash K a y then 1 else 0 := by
  have hh : ∑ r : ZMod K, ∑ x ∈ Y with hash K a x = r, #(tray Y a (hash K a x)) =
      ∑ x ∈ Y, #(tray Y a (hash K a x)) :=
    sum_fiberwise_of_maps_to (fun x _ => mem_univ (hash K a x)) _
  have hx (x : ℕ) : (∑ y ∈ Y, if hash K a x = hash K a y then 1 else 0) =
      #(tray Y a (hash K a x)) := by
    rw [sum_boole]
    exact congrArg Finset.card (filter_congr fun _ _ => eq_comm)
  simp_rw [hx]
  rw [← hh]
  refine sum_congr rfl fun r _ => ?_
  calc
    _ = ∑ _ ∈ tray Y a r, #(tray Y a r) := by simp [sq]
    _ = _ := sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

lemma total_bin (K : ℕ) [NeZero K] (Y : Finset ℕ) (a : ZMod P × ZMod P) :
    ∑ r : ZMod K, #(tray Y a r) = #Y :=
  (card_eq_sum_card_fiberwise (s:=Y) (t:=univ) (f:=hash K a) (fun _ _ => mem_univ _)).symm

lemma whole_census (K P : ℕ) [NeZero K] [Fact P.Prime] (Y : Finset ℕ) :
    ∑ a : ZMod P × ZMod P, census K Y a =
      ∑ x ∈ Y, ∑ y ∈ Y, #(collision P K x y) := by
  simp_rw [census_card]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by rw [sum_boole]; rfl

lemma census_le (P K : ℕ) [Fact P.Prime] [NeZero K] (hy : ∀ y ∈ Y, y < P*K) :
    ∑ a : ZMod P × ZMod P, census K Y a ≤
      #Y*(P*P + #Y*(P*(P/K+1))) := by
  rw [whole_census]
  refine sum_le_card_nsmul _ _ _ fun x hx => ?_
  let f (y : ℕ) := (if x=y then P*P else 0) + P*(P/K+1)
  have he : ∑ y ∈ Y, f y = P*P + #Y*(P*(P/K+1)) := by
    simp [f,sum_add_distrib,hx]
  rw [← he]
  refine sum_le_sum fun y hy' => ?_
  by_cases h : x=y
  · subst y
    simp [f,collision,ZMod.card]
  exact (collision_bound (hy x hx) (hy y hy') h).trans (Nat.le_add_left _ _)

end Erdos749.Inlet
