import Erdos749.DyadicGrowth

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Dyadic
open Erdos749.Cube

open Erdos749.Projection
variable {x : ℕ → ℕ} {S T : Finset ℕ} {a b i j m n : ℕ}

/-!
A Sidon set attaining the high growth rate for bounded menus of
dilations. The finite estimate is in every dyadic shell, not just
along a subsequence.
-/

set_option exponentiation.threshold 1024

lemma uniform_height (hx : Supply x) {k : ℕ} (hk : 4 ≤ k)
    (hn : n ≤ 2^(2^(k+1))) (hi : i < n) :
    x i ≤ 2^(2^(k+11)) := by
  have hh : 4096 ≤ 2^(2^(k+1)) :=
    (show 4096 ≤ 2^12 by decide).trans (Nat.pow_le_pow_right (by decide)
      ((show 12 ≤ 2^4 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))))
  have he : i+4096 ≤ 2^(2^(k+2)) := by
    refine (Nat.add_le_add (hi.le.trans hn) hh).trans ?_
    rw [← mul_two,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_lt_pow_right (by decide) (by omega))
  refine (hx.small i).trans ((Nat.pow_le_pow_left he 512).trans_eq ?_)
  rw [← pow_mul,show k+11 = (k+2)+9 by omega,pow_add _ (k+2)]
  rfl

theorem path_lower (hx : Supply x) {k : ℕ} (hk : 4 ≤ k) (hn : n ≤ 2^(2^(k+1))) :
    2^((k+11)*(n/2^(k+12))) ≤
      ((levels (path x) 2 (n+1)).filter (fun u => 2^n ≤ u)).card := by
  have hh := block_count hx (fun _ hi => uniform_height hx hk hn hi)
  rwa [← pow_mul,← pow_succ'] at hh

/-- At scale n (where 2^(2^k) ≤ n ≤ 2^(2^(k+1))), the number of
points in the nth dyadic shell is exp(Ω(n log log n / log n)).
Only three dilations of the preceding prefix suffice, one of them
the identity. All ordered representation counts are at most two. -/
theorem fast_sidon :
    ∃ (A : Set ℕ) (x : ℕ → ℕ), (∀ n, sumRep A n ≤ 2) ∧
      (∀ n, levels A 2 (n+1+1) ⊆ ({1,2,x n} : Finset ℕ) * levels A 2 (n+1)) ∧
      (∀ n k : ℕ, 4 ≤ k → n ≤ 2^(2^(k+1)) →
        2^((k+11)*(n/2^(k+12))) ≤
          ((levels A 2 (n+1)).filter (fun u => 2^n ≤ u)).card) := by
  obtain ⟨x,hx⟩ := supply
  exact ⟨path x,x,(path_sidon hx).cap,path_step hx,fun _ _ => path_lower hx⟩

end Erdos749.Dyadic
