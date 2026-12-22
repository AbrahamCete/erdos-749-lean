import Erdos749.TideDrift

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise ComplexConjugate
noncomputable section
namespace Erdos749.Tide

variable {a b d i j k l m n N M P D L T K C : ℕ} {A : Set ℕ} {c u v : ℝ}
theorem shore_transfer (B : Set ℕ) (hL : 0 < L) (hm : L ≤ M)
    (wide : ∀ n < N, 4*M ≤ n → c * M ≤ (load A M n : ℝ)) (hc : 0 ≤ c) :
    (dark (raise B L) N).card * c^2 ≤ 4*M*c^2 + swing A N M L + 2*c*breach A B N := by
  let S := (dark (raise B L) N) \ range (4*M)
  have he (n : ℕ) (h : n ∈ S) : n < N ∧ 4*M ≤ n ∧ n ∉ raise B L + raise B L := by
    simpa [S, dark, and_assoc, and_left_comm, and_comm] using h
  let f (x : Loop N) := ‖blur M (pulse A N) x - blur L (pulse A N) x‖ ^ 2
  have hh (n) (hn : n ∈ S) : c^2 ≤ f n + 2*c*((load A L n : ℝ) / L) := by
    obtain ⟨hl,hu,_⟩ := he _ hn
    exact swing_hit hc hm (hL.trans_le hm) (by omega) hl (wide _ hl hu)
  have ix : Set.InjOn (fun i : ℕ => (i : Loop N)) (S : Set ℕ) := by
    intro i hi j hj hij
    have h := congrArg ZMod.val hij
    have := (he i hi).1
    have := (he j hj).1
    simpa only [ZMod.val_natCast_of_lt (by omega : i < 2*N+1),
      ZMod.val_natCast_of_lt (by omega : j < 2*N+1)] using h
  have hd : ∑ i ∈ S, (load A L i : ℝ) / L ≤ breach A B N := by
    apply drain A hL
    intro i hi
    obtain ⟨hu,hl,hh⟩ := he _ hi
    exact ⟨by omega,hu,hh⟩
  have hb : ∑ i ∈ S, f i ≤ swing A N M L := calc
    _ = ∑ x ∈ S.image (fun i : ℕ => (i : Loop N)), f x := (sum_image ix).symm
    _ ≤ ∑ x, f x := sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hs : S.card * c^2 ≤ swing A N M L + 2*c*breach A B N := calc
    _ = ∑ _ ∈ S, c^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, (f i + 2*c*((load A L i : ℝ) / L)) := sum_le_sum hh
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      exact add_le_add hb (mul_le_mul_of_nonneg_left hd (by positivity))
  have hx : (dark (raise B L) N).card ≤ 4*M + S.card := by
    rw [← card_range (4*M)]
    exact (card_le_card (show dark (raise B L) N ⊆ range (4*M) ∪ S from
      fun t ht => by by_cases h : t ∈ range (4*M) <;> simp [h,S,ht])).trans (card_union_le ..)
  have hh' : ((dark (raise B L) N).card : ℝ) ≤ 4*M + S.card := by exact_mod_cast hx
  have h := mul_le_mul_of_nonneg_right hh' (sq_nonneg c)
  rw [add_mul] at h
  rw [add_assoc]
  exact h.trans (add_le_add_right hs _)

@[simp] lemma breach_self (A : Set ℕ) (N : ℕ) : breach A A N = 0 := by
  apply sum_eq_zero
  intro i hi
  exact Nat.eq_zero_of_not_pos fun h => (mem_filter.mp hi).2 (sumRep_pos.mp h)

theorem shore (hL : 0 < L) (hm : L ≤ M)
    (wide : ∀ n < N, 4*M ≤ n → c * M ≤ (load A M n : ℝ)) (hc : 0 ≤ c) :
    (dark (raise A L) N).card * c^2 ≤ 4*M*c^2 + swing A N M L := by
  simpa using shore_transfer A hL hm wide hc

end Erdos749.Tide
