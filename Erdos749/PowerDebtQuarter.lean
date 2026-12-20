import Erdos749.PowerDebtPrice

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Cubic Erdos749.Moment.Marked
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.PowerDebt

/-! A power-law hole budget at cap nine for full, rather than marked,
degree-six input. One target at a time; even a single common profile
is not necessary for the pointwise estimate. -/

variable {a : Coin} {n N : ℕ} {v : Weights} {H : Seq}

lemma price_scale (h : Vertices a n N v) (hn : 1 ≤ n) :
    √((1+mass a (side a n))^3) ≤ 6 * (n:ℝ)^(3/4:ℝ) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h0 := Nat.cast_nonneg (α := ℝ) n
  have hp := mass_pos a (side a n)
  have he : mass a (side a n) ≤ 2*√n := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,sq_sqrt h0]
    norm_num
    exact count_sq h.project
  have hh : 1 ≤ √(n:ℝ) := le_of_sq_le_sq (by rw [sq_sqrt h0,one_pow]; exact hn')
    (by positivity)
  have hm := pow_le_pow_left₀ (by positivity : 0 ≤ 1+mass a (side a n))
    (show 1+mass a (side a n) ≤ 3*√n by linarith) 3
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_sqrt (by positivity),mul_pow,← Real.rpow_mul_natCast h0]
  refine hm.trans ?_
  rw [mul_pow,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast h0]
  norm_num
  gcongr
  norm_num

theorem pointwise (h : Vertices a n N v) (hl : Small a n) (ho : n%2 = 1) :
    1 ≤ 1536 * (n:ℝ)^(3/4:ℝ) * missed n N v := by
  have hu := h.loss
  simp [midProb,ho] at hu
  refine (local_price h hl).trans (mul_le_mul ?_ hu h.project.empty.1 (by positivity))
  linarith only [price_scale h (by omega)]

lemma odd_sum (hn : 20 ≤ N) (hH : ∀ n, 0 ≤ H n)
    (h : ∀ n, N/4 ≤ n → n < N → n%2 = 1 →
      1 ≤ 1536 * (n:ℝ)^(3/4:ℝ) * H n) :
    (N:ℝ)^(1/4:ℝ) / 7680 ≤ ∑ n ∈ range N, H n := by
  let f := fun j : ℕ => 2 * (N/4 + j) + 1
  let T := (range (N/4)).image f
  have hs : T ⊆ range N := by
    intro n hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [mem_range] at hj ⊢
    unfold f
    omega
  have he : T.card = N/4 := by
    unfold T
    rw [card_image_of_injOn,card_range]
    intro i _ j _
    unfold f
    omega
  have hc : (N:ℝ) ≤ 5*T.card := by
    rw [he]
    exact_mod_cast show N ≤ 5*(N/4) by omega
  have hp : (0:ℝ) < N := by exact_mod_cast show 0 < N by omega
  have hu (i) (hi : i ∈ T) : 1 ≤ 1536 * (N:ℝ)^(3/4:ℝ) * H i := by
    have hg := mem_range.mp (hs hi)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    refine (h _ (by unfold f; omega) hg (by unfold f; omega)).trans ?_
    have := hH (f j)
    gcongr
  have hb := sum_le_sum hu
  rw [sum_const,nsmul_eq_mul,mul_one,← Finset.mul_sum] at hb
  have ha := hb.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => hH j)) (by positivity))
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hp (3/4:ℝ))
  rw [← mul_div_assoc,← Real.rpow_add hp]
  norm_num
  linarith only [ha,hc]

theorem quarter (ha : Tendsto a.p atTop (𝓝 0)) (hH : ∀ n, 0 ≤ H n)
    (h : ∀ᶠ n in atTop, ∃ N v, Vertices a n N v ∧ missed n N v ≤ H n) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^(1/4:ℝ) / 7680 ≤ ∑ n ∈ range N, H n := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 ((small_late ha).and h)
  filter_upwards [eventually_ge_atTop (4*k+20)] with N hN
  refine odd_sum (by omega) hH ?_
  intro n hn _ ho
  obtain ⟨hl,M,v,hv,hh⟩ := hk n (by omega)
  exact (pointwise hv hl ho).trans (mul_le_mul_of_nonneg_left hh (by positivity))

end Erdos749.Moment.PowerDebt
