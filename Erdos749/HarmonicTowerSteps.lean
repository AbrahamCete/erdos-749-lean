import Erdos749.CascadeAssemble

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.HarmonicTower

/-! The activation cuts are a discrete harmonic integral. Increment
the cut at step i+1 by just over B/(2m-i) and keep two extra units for
the integer error in the prime-product test. -/

variable (m B : ℕ)

def cut : ℕ → ℕ
  | 0 => 0
  | i+1 => cut i + (B/(2*m-i)+1)

def area : ℕ → ℕ
  | 0 => 0
  | i+1 => area i + (cut m B (i+1)+2)

lemma cut_inc : Monotone (cut m B) :=
  monotone_nat_of_le_succ (fun i => by rw [cut]; exact Nat.le_add_right _ _)

lemma area_inc : Monotone (area m B) :=
  monotone_nat_of_le_succ (fun i => by rw [area]; omega)

variable {m} {i j : ℕ}

lemma step_bounds (hi : i < m) :
    B ≤ (2*m-i)*(B/(2*m-i)+1) ∧
    (2*m-i)*(B/(2*m-i)+1) ≤ B+2*m := by
  have he := Nat.mod_add_div B (2*m-i)
  have hl := Nat.mod_lt B (by omega : 0 < 2*m-i)
  rw [mul_add,mul_one]
  omega

lemma area_bounds (hi : i ≤ m) :
    (B+2)*i ≤ area m B i + (2*m-i)*cut m B i ∧
    area m B i + (2*m-i)*cut m B i ≤ (B+2*m+2)*i := by
  induction i with
  | zero => simp [cut,area]
  | succ i ih =>
    obtain ⟨hl,hu⟩ := ih (by omega)
    obtain ⟨h₁,h₂⟩ := step_bounds B hi
    have he : area m B (i+1)+(2*m-(i+1))*cut m B (i+1) =
        area m B i+(2*m-i)*cut m B i + (2*m-i)*(B/(2*m-i)+1)+2 := by
      rw [area,cut]
      have hx := congrArg (· * (cut m B i + (B/(2*m-i)+1)))
        (show 2*m-(i+1)+1 = 2*m-i by omega)
      linarith only [hx]
    rw [he]
    constructor <;> linarith only [hl,hu,h₁,h₂]

/-- All deeper layers can pay the larger price at an outer activation. -/
lemma deeper (hij : i ≤ j) (hj : j ≤ m) :
    B*j ≤ area m B i + (2*m-i)*cut m B j := by
  have hh : area m B j ≤ area m B i+(j-i)*(cut m B j+2) := by
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ k h ih =>
      have hx := ih (by omega)
      have hh : (k-i)*(cut m B k+2) ≤ (k-i)*(cut m B (k+1)+2) :=
        Nat.mul_le_mul_left (k-i) (Nat.add_le_add_right
        (cut_inc m B (Nat.le_succ k)) 2)
      rw [area,show k+1-i=k-i+1 by omega,add_mul,one_mul]
      linarith only [hx,hh]
  have hy := (area_bounds B hj).1
  have h : (2*m-i)*cut m B j = ((2*m-j)+(j-i))*cut m B j := by
    congr 1; omega
  rw [h]
  linarith only [hh,hy,show j-i ≤ j from Nat.sub_le _ _]

end Erdos749.HarmonicTower
