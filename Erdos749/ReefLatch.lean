import Erdos749.CoralCoherence

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

open Polynomial

def Latch (P Q : ℤ[X]) (k : ℕ) :=
  ∃ A B, A*P+B*Q = C (k : ℤ)

variable {P Q T U V : ℤ[X]}

lemma Latch.one (P : ℤ[X]) : Latch P 1 1 :=
  ⟨0,1,by simp⟩

lemma Latch.mul (h : Latch P Q k) (g : Latch P T n) : Latch P (Q*T) (k*n) := by
  obtain ⟨A,B,h⟩ := h
  obtain ⟨D,E,g⟩ := g
  refine ⟨A*(D*P+E*T)+B*Q*D,B*E,?_⟩
  rw [Nat.cast_mul,map_mul,←h,←g]; ring

lemma Latch.pow (h : Latch P Q k) (n : ℕ) : Latch P (Q^n) (k^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact Latch.one _
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

lemma Latch.of_dvd (h : Latch P Q k) (g : T ∣ Q) : Latch P T k := by
  obtain ⟨A,B,h⟩ := h
  obtain ⟨D,rfl⟩ := g
  exact ⟨A,B*D,by rw [← h]; ring⟩

/-- All the factors are pairwise coprime up to a single fixed scalar,
even after substituting any integral field size. -/
theorem latch_top (hd : 0 < d) (h : P*Q = X^d-1) : Latch P Q d := by
  have he := congrArg (derivative (R := ℤ)) h
  rw [derivative_mul,map_sub,derivative_X_pow,derivative_one,sub_zero] at he
  refine ⟨X*derivative Q - C (d:ℤ)*Q, X*derivative P,?_⟩
  have hs : X*X^(d-1) = (X:ℤ[X])^d := by rw [← pow_succ',Nat.sub_add_cancel hd]
  linear_combination X*he - C (d:ℤ)*h + C (d:ℤ)*hs

theorem Latch.specialize (h : Latch P Q k) (z : ℤ) :
    ∃ a b : ℤ, a*P.eval z+b*Q.eval z = k := by
  obtain ⟨A,B,h⟩ := h
  exact ⟨A.eval z,B.eval z,by simpa using congrArg (eval z) h⟩

end Erdos749.Reef
