import Erdos749.TideGauge

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise ComplexConjugate
noncomputable section
namespace Erdos749.Tide

variable {a b d i j k l m n N M P D L T K C : ℕ} {A : Set ℕ} {c u v : ℝ}
/-! A capped set may have different marks and may change with the
horizon. Only the ordered pairs in the source whose sums it loses are
charged, once each, before averaging. -/

variable {B : Set ℕ} {S : Finset ℕ}

def breach (A B : Set ℕ) (N : ℕ) : ℕ :=
  ∑ n ∈ dark B N, sumRep A n

lemma scrape (hi : i < L) (hs : ∀ n ∈ S, L ≤ n ∧ n < N ∧ n ∉ raise B L + raise B L) :
    ∑ n ∈ S, sumRep A (n-i) ≤ breach A B N := by
  let f (n : ℕ) := n-i
  have he : S.image f ⊆ dark B N := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    obtain ⟨hl,hu,hd⟩ := hs _ hn
    refine mem_filter.mpr ⟨mem_range.mpr (by unfold f; omega),fun h => hd ?_⟩
    simpa [f,Nat.sub_add_cancel (by omega : i ≤ n)] using cover hi h
  have ht : Set.InjOn f (S : Set ℕ) := by
    intro a ha b hb he'
    have h := (hs a ha).1
    have h' := (hs b hb).1
    unfold f at he'
    omega
  rw [← sum_image (f:=sumRep A) ht]
  exact sum_le_sum_of_subset he

lemma drain (A : Set ℕ) (hL : 0 < L)
    (hs : ∀ n ∈ S, L ≤ n ∧ n < N ∧ n ∉ raise B L + raise B L) :
    ∑ n ∈ S, (load A L n : ℝ) / L ≤ breach A B N := by
  have hh : ∑ n ∈ S, load A L n ≤ L * breach A B N := by
    unfold load
    rw [sum_comm]
    exact (sum_le_sum (g:=fun _ => breach A B N) fun i hi =>
      scrape (mem_range.mp hi) hs).trans_eq (by rw [sum_const,card_range,smul_eq_mul])
  rw [← sum_div, ← Nat.cast_sum,div_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast hh

lemma swing_hit (hc : 0 ≤ c) (hL : L ≤ M) (hm : 0 < M) (hl : M ≤ n) (hn : n < N)
    (hw : c * M ≤ (load A M n : ℝ)) :
    c^2 ≤ ‖blur M (pulse A N) (n : Loop N) - blur L (pulse A N) n‖^2 +
      2*c*((load A L n : ℝ) / L) := by
  let x := blur M (pulse A N) (n : Loop N)
  let y := blur L (pulse A N) (n : Loop N)
  have he : c ≤ ‖x‖ := by
    rw [show ‖x‖ = _ from roll A hl hn]
    exact (le_div_iff₀ (by positivity)).mpr hw
  have hd : c ≤ ‖x-y‖ + ‖y‖ := he.trans (norm_le_norm_sub_add _ _)
  rw [← roll A (hL.trans hl) hn]
  change c^2 ≤ ‖x-y‖^2 + 2*c*‖y‖
  nlinarith only [mul_le_mul_of_nonneg_left hd hc, sq_nonneg (c-‖x-y‖)]

end Erdos749.Tide
