import Erdos749.SevenDebtSupport

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Cubic Erdos749.Moment.Marked Erdos749.Moment.PowerDebt
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.SevenDebt

/-! The scale R=N^(1/16) balances N*R^10, the total support
squared, and the term R^13 times the cumulative price. -/

variable {a : Coin} {n N : ℕ} {H : Seq} {C R M b s : ℝ}

lemma interval (a : Coin) (hn : 20 ≤ N) (hr : 1 ≤ R) (hH : ∀ n, 0 ≤ H n)
    (h : ∀ n, N/4 ≤ n → n < N → n%2 = 1 →
      R^10 ≤ 1600*R^13*H n + 4*(live a n).card) :
    N*R^10 ≤ 8000*R^13*(∑ n ∈ range N, H n) + 20*((supp a N).card:ℝ)^2 := by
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
  have hu (i) (hi : i ∈ T) : R^10 ≤ 1600*R^13*H i + 4*(live a i).card := by
    have hg := mem_range.mp (hs hi)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact h _ (by unfold f; omega) hg (by unfold f; omega)
  have hb := sum_le_sum hu
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hb
  have hp : 0 < R := by linarith
  have hm := sum_le_sum_of_subset_of_nonneg hs (f := H) fun j _ _ => hH j
  linarith only [hb,mul_le_mul_of_nonneg_right hc (pow_nonneg hp.le 10),
    mul_le_mul_of_nonneg_left hm (pow_nonneg hp.le 13),pairs a hs]

lemma tradeoff (ha : Tendsto a.p atTop (𝓝 0)) (hH : ∀ n, 0 ≤ H n) (h : Along a H) :
    ∀ᶠ N : ℕ in atTop, ((N:ℝ)^(13/16:ℝ))^2 ≤
      8000*(N:ℝ)^(13/16:ℝ)*(∑ n ∈ range N, H n) + 20*((supp a N).card:ℝ)^2 := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 ((PowerDebt.small_late ha).and h)
  filter_upwards [eventually_ge_atTop (4*k+20)] with N hN
  let R := (N:ℝ)^(1/16:ℝ)
  have hp : 1 ≤ (N:ℝ) := by exact_mod_cast show 1 ≤ N by omega
  have hs : (0:ℝ) < N := by linarith
  have hr : 1 ≤ R := Real.one_le_rpow hp (by norm_num)
  have he : R^13 = (N:ℝ)^(13/16:ℝ) := by
    unfold R
    rw [← Real.rpow_mul_natCast hs.le]
    norm_num
  have hh : N*R^10 = ((N:ℝ)^(13/16:ℝ))^2 := by
    unfold R
    rw [← Real.rpow_mul_natCast hs.le,← Real.rpow_mul_natCast hs.le]
    conv_lhs => lhs; rw [← Real.rpow_one (N:ℝ)]
    rw [← Real.rpow_add hs]
    norm_num
  rw [← hh,← he]
  refine interval a (by omega) hr hH ?_
  intro n hn _ ho
  obtain ⟨hl,L,v,hv,hh⟩ := hk n (by omega)
  have hu := hv.toVertices.loss
  simp [midProb,ho] at hu
  have ht := hu.trans hh
  exact (hv.trade hl hr).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left ht (by positivity)) _)

lemma combine_bounds (hm : 0 < M) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (he : M^2 ≤ 8000*M*b + 20*s^2) (ht : s ≤ C*(1+b)) :
    M ≤ (8000+20*C)*(1+b) := by
  by_contra! h
  have hu : s ≤ M := by linarith only [ht,h,hb,hm]
  linarith only [he,mul_le_mul_of_nonneg_left hu hs,mul_le_mul_of_nonneg_left ht hm.le,
    mul_lt_mul_of_pos_left h hm,hm]

/-- At ordered cap nine every common vanishing profile and even
separate late-target laws matching all seven-wise vertex marginals
cost at least a constant times N^(13/16) in expected ordered holes. -/
theorem thirteen (ha : Tendsto a.p atTop (𝓝 0)) (hH : ∀ n, 0 ≤ H n) (h : Along a H) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c*(N:ℝ)^(13/16:ℝ) ≤ ∑ n ∈ range N, H n := by
  obtain ⟨C,hc,hs⟩ := support_price ha hH h
  let D := 8000+20*C
  have hd : 0 < D := by unfold D; positivity
  have he : Tendsto (fun N : ℕ => (N:ℝ)^(13/16:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 13/16)).comp tendsto_natCast_atTop_atTop
  refine ⟨1/(2*D),by positivity,?_⟩
  filter_upwards [tradeoff ha hH h,he.eventually (eventually_ge_atTop (2*D))] with N hn hb
  have hm : 0 < (N:ℝ)^(13/16:ℝ) := lt_of_lt_of_le (by positivity : 0 < 2*D) hb
  have hu := combine_bounds hm (sum_nonneg fun n _ => hH n) (by positivity) hn (hs N)
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  change _ ≤ D * _ at hu
  linarith only [hu,hb]

/-- The individual estimate does not need a common profile. -/
theorem Seven.pointwise {v : Weights} (h : Seven a n N v) (hl : Small a n) (ho : n%2 = 1) :
    1 ≤ 12800*(n:ℝ)^(3/10:ℝ)*missed n N v := by
  let R := 2*(n:ℝ)^(1/10:ℝ)
  have hn : (1:ℝ) ≤ n := by exact_mod_cast show 1 ≤ n by omega
  have hn' := Nat.cast_nonneg (α := ℝ) n
  have hr : 1 ≤ R := by
    unfold R
    linarith only [Real.one_le_rpow hn (by norm_num : (0:ℝ) ≤ 1/10)]
  have he : R^3 = 8*(n:ℝ)^(3/10:ℝ) := by
    unfold R
    rw [mul_pow,← Real.rpow_mul_natCast hn']
    norm_num
  have hb : PowerDebt.mass a (side a n) ≤ R^5 := by
    apply le_of_sq_le_sq _ (by unfold R; positivity)
    refine (count_sq h.toVertices.project).trans ?_
    unfold R
    rw [← pow_mul,mul_pow,← Real.rpow_mul_natCast hn']
    norm_num
    linarith only [hn]
  have hu := h.toVertices.loss
  simp [midProb,ho] at hu
  have hh := h.sparse hl hr hb
  rw [he] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (n:ℝ)^(3/10:ℝ))]

end Erdos749.Moment.SevenDebt
