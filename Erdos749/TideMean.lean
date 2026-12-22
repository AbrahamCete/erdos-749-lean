import Erdos749.TideProfile

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise ComplexConjugate
noncomputable section
namespace Erdos749.Tide

variable {a b d i j k l m n N M P D L T K C : ℕ} {A : Set ℕ} {c u v : ℝ}
/-! Gain macroscopic fill by sliding a second interval along the
anti-diagonal. No differentiability or pointwise convolution limit
is assumed. -/

def wing (A : Set ℕ) (n M x : ℕ) := row A (n+1-x-M) M

lemma wedge (A : Set ℕ) (h : 4*M ≤ n) :
    ∑ x ∈ row A (n/4) (n/4), (wing A n M x).card ≤ load A M n := by
  let S := (row A (n/4) (n/4)).sigma (wing A n M)
  let f (z : Σ _ : ℕ, ℕ) := n - (z.1+z.2)
  have he (z) (hz : z ∈ S) :
      f z < M ∧ (z.1,z.2) ∈ fibers A (n-f z) := by
    obtain ⟨hl,hu⟩ := mem_sigma.mp hz
    obtain ⟨_,hb,hx⟩ := mem_row.mp hl
    obtain ⟨hc,hd,hy⟩ := mem_row.mp hu
    unfold f
    exact ⟨by omega,mem_fibers.mpr ⟨by simp; omega,hx,hy⟩⟩
  have ht : Set.MapsTo f (S : Set (Σ _ : ℕ, ℕ)) (range M : Set ℕ) :=
    fun z hz => mem_range.mpr (he _ hz).1
  rw [← card_sigma,card_eq_sum_card_fiberwise ht]
  apply sum_le_sum
  intro i _
  rw [sumRep_eq]
  refine card_le_card_of_injOn (fun z => (z.1,z.2)) ?_ ?_
  · intro z hz
    obtain ⟨hz,hi⟩ := mem_filter.mp hz
    exact hi ▸ (he _ hz).2
  · rintro ⟨x,y⟩ _ ⟨x',y'⟩ _ hh
    simpa using hh

lemma macro_at (hc : 0 < c) (h : 4*M ≤ n) (hm : 0 < M) (hu : n+1 ≤ T*M)
    (hk : K ≤ n/4) (hT : 2 ≤ T)
    (hs : ∀ i j : ℕ, K ≤ i → i+j ≤ T*j →
      c*j ≤ (row A i j).card * √((i+j : ℕ) : ℝ)) :
    c^2/8 * M ≤ (load A M n : ℝ) := by
  let S := row A (n/4) (n/4)
  let r := √((n+1 : ℕ) : ℝ)
  have hr : 0 ≤ r := sqrt_nonneg _
  have hx : c*(↑(n/4 : ℕ) : ℝ) ≤ S.card * r := by
    apply (hs _ _ hk (by nlinarith only [Nat.mul_le_mul_right (n/4) hT] : n/4+n/4 ≤ T*(n/4))).trans
    unfold S r
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.cast_le.mpr (by omega))) (by positivity)
  have hy : (S.card : ℝ) * (c*M) ≤ (load A M n : ℝ) * r := calc
    _ = ∑ _ ∈ S, c * M := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ S, ((wing A n M x).card : ℝ) * r := by
      apply sum_le_sum
      intro x hz
      obtain ⟨_,hl,_⟩ := mem_row.mp hz
      refine (hs (n+1-x-M) M (by omega) (by omega)).trans ?_
      unfold wing r
      exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.cast_le.mpr (by omega))) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul,← Nat.cast_sum]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast wedge A h) hr
  have hv : ((n+1 : ℕ) : ℝ) ≤ 8*↑(n/4 : ℕ) := by
    exact_mod_cast (show n+1 ≤ 8*(n/4) by omega)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((n+1 : ℕ) : ℝ))
  have hr' : r^2 = ((n+1 : ℕ) : ℝ) := sq_sqrt (by positivity)
  calc
    _ ≤ c^2/8 * M * (8*↑(n/4 : ℕ)) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = (c*↑(n/4 : ℕ)) * (c*M) := by ring
    _ ≤ S.card * r * (c*M) := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = S.card * (c*M) * r := by ring
    _ ≤ load A M n * r * r := mul_le_mul_of_nonneg_right hy hr
    _ = _ := by rw [mul_assoc, ← sq,hr']

theorem Macro.broad (h : Macro A c) (hc : 0 < c) : Broad A (c^2/8) := by
  intro T hT
  obtain ⟨K,hK⟩ := h (2*T) (by positivity)
  filter_upwards [eventually_ge_atTop ((K+1)*T)] with N hN n hn hm
  have hx : K+1 ≤ N / T := (Nat.le_div_iff_mul_le hT).mpr hN
  have hl : N < (N/T+1)*T := (Nat.div_lt_iff_lt_mul hT).mp (Nat.lt_succ_self _)
  have hz : n+1 ≤ 2*T*(N/T) := by nlinarith
  exact macro_at hc hm (by omega) hz (K:=K) (by omega) (by omega) hK

end Erdos749.Tide
