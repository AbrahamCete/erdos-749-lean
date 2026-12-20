import Erdos749.ShardBudget

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Shard

variable (a : Pulse.Kit) (P : Price) {k l N J : ℕ}

lemma rare_risk (hf : Funded a P) (hN : 2*k ≤ N) (hl : a.start ≤ l) (ht : l < k) :
    Risk (space (fieldSize a) N) (2^(3*k)) (fun w => Rare a P (extend w) k l) := by
  let p := fieldSize a
  let f := fun w : Draw p N => ((lens a).triples (extend w) k l (a.pool k l)).card
  apply Risk.markov (T := 2^(a.rate*k+P k l*a.g))
    (f := fun w => f w * 2^(5*k+(3*k)*(a.g+1))) (by positivity) _ (fun _ _ h => h)
  have he := (lens a).triple_total hN (bounded a k l) (a.mates ht)
  apply le_of_mul_le_mul_right _ (pow_pos (pow_pos (Fact.out (p := p.Prime)).pos (k-l)) 2)
  rw [← Finset.sum_mul]
  calc
    _ = ((∑ w ∈ space p N, f w) * (p^(k-l))^2)*2^(8*k+(3*k)*(a.g+1)) := by
      rw [show 8*k+(3*k)*(a.g+1) = 5*k+(3*k)*(a.g+1)+3*k by omega,pow_add _ _ (3*k)]
      change _ * _ * (p^(k-l))^2 = _
      ring
    _ ≤ ((a.pool k l).card*(2^(a.e*(k-l)))^2*(space p N).card)*2^(8*k+(3*k)*(a.g+1)) :=
      Nat.mul_le_mul_right _ he
    _ ≤ (2^(a.rate*k+a.bill k l)*(2^(a.e*(k-l)))^2*(space p N).card)*2^(8*k+(3*k)*(a.g+1)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (a.pool_count hl ht)))
    _ = 2^(a.rate*k+a.bill k l+2*(a.e*(k-l))+(8*k+(3*k)*(a.g+1)))*(space p N).card := by
      rw [pow_add _ (_+2*(a.e*(k-l))),pow_add _ (_+a.bill k l),mul_comm 2 (a.e*(k-l)),pow_mul]
      ring
    _ ≤ 2^(a.rate*k+P k l*a.g+2*(a.D*(k-l)))*(space p N).card :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by have := hf hl ht; omega))
    _ = 2^(a.rate*k+P k l*a.g)*(space p N).card*((2^a.D)^(k-l))^2 := by
      rw [pow_add,mul_comm 2 (a.D*(k-l)),pow_mul,pow_mul]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left (wide a) _) _)

/-- One triangular matrix, simultaneously controlling all mixed bands. -/
theorem rows (hf : Funded a P) (hj : a.L (fieldSize a) ≤ J) (N : ℕ) :
    ∃ R : Matrix a, ∀ k ≥ J, k ≤ N → ∀ l ∈ Ico J k, Ready a P R k l := by
  let F := fun k l (w : Draw (fieldSize a) (2*N)) => Ready a P (extend w) k l
  have hh : ∀ k ≥ J, k ≤ N → ∀ l ∈ Ico J k,
      Risk (space (fieldSize a) (2*N)) (2^(2*k)) (F k l) := by
    intro k hk hk' l hl
    obtain ⟨hl,ht⟩ := mem_Ico.mp hl
    unfold Pulse.Kit.L at hj
    have hu : 2*2^(2*k) ≤ 2^(3*k) := by
      rw [mul_comm,← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact Risk.and ((thin_risk a (Nat.mul_le_mul_left 2 hk') (by omega) (by omega) ht).shrink
      (hu.trans (Nat.pow_le_pow_right (by decide) (by omega))))
      ((rare_risk a P hf (Nat.mul_le_mul_left 2 hk') (by omega) ht).shrink hu)
  have h₀ : 1 ≤ J := by unfold Pulse.Kit.L deadline at hj; omega
  obtain ⟨w,_,hw⟩ := lottery (F := F)
    (show (space (fieldSize a) (2*N)).Nonempty from univ_nonempty) h₀ hh
  exact ⟨extend w,hw⟩

end Erdos749.Shard
