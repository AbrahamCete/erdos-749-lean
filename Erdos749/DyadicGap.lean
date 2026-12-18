import Erdos749.CubeSelection

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Dyadic
open Erdos749.Cube

/-!
A no-gap principle. In a nontrivial equality of four dilated positive
integers with no vanishing proper subsum, a large gap between groups
of exponents would separate the groups modulo a power of two.
-/

abbrev Four := Fin 4 → ℕ

def clash (a : Four) : Prop :=
  a 0+a 1=a 2+a 3 ∧ a 0 ≠ a 2 ∧ a 0 ≠ a 3

def scaled (e a : Four) : Four := fun j => 2^(e j)*a j

def low (e : Four) (n : ℕ) := univ.filter (fun j => e j ≤ n)

variable {e a : Four} {n K : ℕ}

lemma low_mem {j : Fin 4} : j ∈ low e n ↔ e j ≤ n := by simp [low]

lemma no_part (hp : ∀ i, 0 < a i) (h : clash a)
    {g : Pattern} (hne : g.Nonempty) (hpr : g ≠ univ) :
    (if 0 ∈ g then a 0 else 0) + (if 1 ∈ g then a 1 else 0) ≠
    (if 2 ∈ g then a 2 else 0) + (if 3 ∈ g then a 3 else 0) := by
  intro he
  have hh (i : Fin 4) : (0:ℚ) < a i := by exact_mod_cast hp i
  apply proper_part hne hpr (hh 0) (hh 1) (hh 2) (hh 3)
    (by exact_mod_cast h.1) (by exact_mod_cast h.2.1) (by exact_mod_cast h.2.2)
  rw [part,sub_sub,sub_eq_zero]
  exact_mod_cast he

lemma no_gap (hp : ∀ i, 0 < a i) (hu : ∀ i, a i ≤ 2^K) (h : clash (scaled e a))
    (hne : (low e n).Nonempty) (hpr : low e n ≠ univ) :
    ∃ i, n < e i ∧ e i < n+(K+2) := by
  by_contra! hgap
  let M := 2^(n+(K+2))
  let v (i : Fin 4) := if i ∈ low e n then scaled e a i else 0
  have hv (i : Fin 4) : v i ≤ 2^(n+K) := by
    unfold v
    split
    · rename_i hi
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (low_mem.mp hi)) (hu i)
    · exact Nat.zero_le _
  have hm : 2^(n+K)+2^(n+K) < M := by
    unfold M
    rw [← add_assoc,pow_add _ _ 2]
    have : 0 < 2^(n+K) := by positivity
    omega
  have hr (i : Fin 4) : scaled e a i % M = v i := by
    by_cases hi : i ∈ low e n
    · have hvi : v i < M := (hv i).trans_lt ((Nat.le_add_right _ _).trans_lt hm)
      simp only [v,hi,ite_true] at hvi ⊢
      exact Nat.mod_eq_of_lt hvi
    · have he : M ∣ scaled e a i :=
        dvd_mul_of_dvd_left (pow_dvd_pow _ (hgap i (lt_of_not_ge (mt low_mem.mpr hi)))) _
      exact (Nat.mod_eq_zero_of_dvd he).trans (ite_eq_right hi).symm
  have hadd (i j : Fin 4) : (scaled e a i+scaled e a j) % M = v i+v j := by
    rw [Nat.add_mod,hr,hr,Nat.mod_eq_of_lt ((Nat.add_le_add (hv i) (hv j)).trans_lt hm)]
  have he := congrArg (· % M) h.1
  rw [hadd,hadd] at he
  exact no_part (fun i => Nat.mul_pos (by positivity) (hp i)) h hne hpr he

end Erdos749.Dyadic
