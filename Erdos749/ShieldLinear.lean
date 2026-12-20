import Erdos749.ShieldRefund

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa Erdos749.Moment.Prism
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Shield

/-! The diagonal localizer is unperturbed: cubic squared times
any single bit has degree at most seven. -/

open Exposure
variable {a : Coin} {n N : ℕ} {S T : V} {P : M}

lemma recover_cubic (a : Coin) (c : M) (ht : T ⊆ S) (hc : T.card ≤ 1) :
    Octa.E a S (Localize.cubic S c ^ 2 * Marked.test T) =
      (Draw.coin a S).E (Localize.cubic S c ^ 2 * Marked.test T) := by
  rw [sq,Localize.cubic,Finset.sum_mul,Finset.sum_mul,map_sum,map_sum]
  refine sum_congr rfl fun X hx => ?_
  rw [Finset.mul_sum,Finset.sum_mul,map_sum,map_sum]
  refine sum_congr rfl fun Y hy => ?_
  have hu := union_subset (union_subset (Localize.in_three.mp hx).1 (Localize.in_three.mp hy).1) ht
  have hh : ¬ Balanced (X ∪ Y ∪ T) := by
    intro hb
    have := hb.card
    have := card_union_le X Y
    have := card_union_le (X ∪ Y) T
    have := (Localize.in_three.mp hx).2
    have := (Localize.in_three.mp hy).2
    omega
  rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,Localize.test_mul,
    Localize.test_mul,map_smul,map_smul,map_smul,map_smul,Octa.read a hu,Octa.kernel,
    ite_eq_right hh]
  have hw : (Draw.coin a S).E (Marked.test (X ∪ Y ∪ T)) = wt a (X ∪ Y ∪ T) :=
    coin_match _ _ _ _ hu le_rfl
  rw [hw]

lemma recover (a : Coin) (hP : Exposure.Polynomial 3 N P) (ht : T ⊆ range N) (hc : T.card ≤ 1) :
    Octa.E a (range N) (P^2 * Marked.test T) =
      (Draw.coin a (range N)).E (P^2 * Marked.test T) := by
  obtain ⟨c,hc'⟩ := hP
  have he (F : V) (hF : F ⊆ range N) :
      (P^2 * Marked.test T) F = (Localize.cubic (range N) c ^ 2 * Marked.test T) F := by
    simp only [Pi.mul_apply,Pi.pow_apply,hc' _ hF,Localize.cubic,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul]
    rfl
  rw [Octa.cong a he,(Draw.on_coin a _).congr he,recover_cubic a c ht hc]

lemma recover_empty (a : Coin) (hP : Exposure.Polynomial 3 N P) :
    Octa.E a (range N) (P^2) = (Draw.coin a (range N)).E (P^2) := by
  have he : Marked.test ∅ = 1 := by ext; simp [Marked.test]
  simpa only [he,mul_one] using recover a hP (empty_subset _) (by simp)

lemma recover_diag (a : Coin) (hP : Exposure.Polynomial 3 N P) (n) :
    Octa.E a (range N) (P^2 * D n) = (Draw.coin a (range N)).E (P^2 * D n) := by
  by_cases hh : n%2=0 ∧ n/2 < N
  · have he : D n = Marked.test {n/2} := by
      ext F
      simp only [D,Moment.diag,hh.1,true_and,Marked.test,singleton_subset_iff]
      split <;> norm_num
    rw [he,recover a hP (singleton_subset_iff.mpr (mem_range.mpr hh.2)) (by simp)]
  have he (F : V) (hf : F ⊆ range N) : (P^2 * D n) F = (0:M) F := by
    have hh' : ¬ (n%2=0 ∧ n/2 ∈ F) := fun h => hh ⟨h.1,mem_range.mp (hf h.2)⟩
    simp [D,Moment.diag,hh']
  rw [Octa.cong a he,(Draw.on_coin _ _).congr he,map_zero,map_zero]

lemma diagonal (a : Coin) (hP : Exposure.Polynomial 3 N P) (n) :
    let ψ := Octa.E a (range N)
    0 ≤ ψ (P^2 * D n) ∧ ψ (P^2 * D n) ≤ ψ (P^2) ∧
      (midProb a n = 0 → ψ (P^2 * D n) = 0) := by
  dsimp only
  rw [recover_diag _ hP,recover_empty _ hP]
  refine ⟨(Draw.coin _ _).pos _ ?_,(Draw.on_coin _ _).mono ?_,?_⟩
  · intro F
    exact mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  · intro F _
    exact mul_le_of_le_one_right (sq_nonneg _) (by
      unfold D Moment.diag; split <;> norm_num)
  intro hm
  rw [Draw.coin_E,Coin.E]
  apply sum_eq_zero
  intro F _
  by_cases hh : n%2=0 ∧ n/2 ∈ F
  · rw [midProb,ite_eq_left hh.1] at hm
    rw [Coin.wt,prod_eq_zero hh.2 hm,zero_mul,zero_mul]
  simp [D,Moment.diag,hh]

end Erdos749.Moment.Shield
