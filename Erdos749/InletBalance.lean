import Erdos749.InletCensus

/-! A balanced shear for a whole, arbitrary past. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}

variable [Fact P.Prime] [NeZero K] {a : ZMod P × ZMod P}

lemma choose_census (P K : ℕ) [Fact P.Prime] [NeZero K]
    (hy : ∀ y ∈ Y, y < P*K) (hh : #Y ≤ P) :
    ∃ a : ZMod P × ZMod P, K * census K Y a ≤ #Y^2 + 2*K*#Y := by
  have he : K * (#Y*(P*P + #Y*(P*(P/K+1)))) ≤
      P*P * (#Y^2 + 2*K*#Y) := by
    have hu := Nat.mul_div_le P K
    have hv := Nat.mul_le_mul_right (#Y^2*P) hu
    have hw := Nat.mul_le_mul_right (K*P*#Y) hh
    nlinarith
  obtain ⟨a,_,ha⟩ := exists_le_of_sum_le (f:=fun a : ZMod P × ZMod P => K*census K Y a)
    (g:=fun _ => #Y^2 + 2*K*#Y) univ_nonempty (by
      rw [← mul_sum,sum_const,card_univ,Fintype.card_prod,ZMod.card]
      exact (Nat.mul_le_mul_left _ (census_le P K hy)).trans he)
  exact ⟨a,ha⟩

omit [Fact P.Prime] in
lemma fee (f : ZMod K → ℕ) (h : ∑ r, f r = n) (z : ZMod K) (hu : n ≤ u)
    (hz : 2*u < K * f z) :
    2*n*K*n + u^2 < K*(K*∑ r, (f r)^2) + K*n^2 := by
  have h₁ (r : ZMod K) :
      2*n*K*f r + (if r=z then u^2 else 0) ≤ K^2*(f r)^2 + n^2 := by
    split
    · subst r
      nlinarith [Nat.mul_self_le_mul_self (show n+u ≤ K*f z by omega)]
    · nlinarith [sq_nonneg ((K:ℤ)*f r-n)]
  have h₂ : 2*n*K*f z + (if z=z then u^2 else 0) < K^2*(f z)^2+n^2 := by
    simp only [↓reduceIte]
    nlinarith [Nat.mul_self_lt_mul_self (show n+u < K*f z by omega),
      Nat.mul_le_mul_left n (show n+u ≤ K*f z by omega)]
  have hs := sum_lt_sum (s:=univ) (fun r _ => h₁ r) ⟨z,mem_univ _,h₂⟩
  simp only [sum_add_distrib,← mul_sum,h,sum_ite_eq',mem_univ,↓reduceIte,sum_const,
    card_univ,ZMod.card,smul_eq_mul,sq] at hs
  rw [← mul_assoc K K]
  simpa only [sq,mul_left_comm] using hs

theorem balance (P K : ℕ) [Fact P.Prime] [NeZero K]
    (hy : ∀ y ∈ Y, y < P*K) (hh : #Y ≤ u) (hu : u ≤ P) (hk : 2*K^2 ≤ u) :
    ∃ a : ZMod P × ZMod P, ∀ z : ZMod K, K * #(tray Y a z) ≤ 2*u := by
  obtain ⟨a,ha⟩ := choose_census P K hy (hh.trans hu)
  refine ⟨a,fun z => ?_⟩
  by_contra! hz
  have hf := fee _ (total_bin K Y a) z hh hz
  change _ < K*(K*census K Y a) + _ at hf
  have hw := Nat.mul_le_mul hk hh
  nlinarith [Nat.mul_le_mul_left K ha]

end Erdos749.Inlet
