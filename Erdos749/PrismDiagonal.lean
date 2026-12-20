import Erdos749.PrismCriterion

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Prism

open Exposure

variable {i n N : ℕ} {a : Coin} {v : Draw Bits}

lemma center_fall (hn : 2*i < N) (hm : matchD 7 a (range N) v) (j : ℕ) (hj : j ≤ 3) :
    v.E (fun F => query {i} F * fall j (count (2*i) F)) =
      a.p i * Cubic.moment a j (2*i) := by
  have he (F) : query {i} F * fall j (count (2*i) F) = (j.factorial:ℝ) *
      ∑ U ∈ powersetCard j (slots (2*i)), query (insert i (ends (2*i) U)) F := by
    rw [count,Marked.fall_eq (S := hits (2*i) F) (filter_subset _ _ : hits (2*i) F ⊆ slots (2*i)),
      mul_left_comm,Finset.mul_sum]
    congr 1
    refine sum_congr rfl fun U hU => ?_
    simp only [Marked.test,query,insert_subset_iff,singleton_subset_iff,
      ends_sub (mem_powersetCard.mp hU).1]
    split_ifs <;> simp_all only [not_true_eq_false, and_false,false_and,zero_mul,mul_zero,
      one_mul,and_self]
  simp_rw [he]
  rw [Draw.scale,Draw.sum_E,Marked.elem_eq,Marked.elem,mul_left_comm (a.p i)]
  congr 1
  rw [Finset.mul_sum]
  refine sum_congr rfl fun U hU => ?_
  obtain ⟨hu,hc⟩ := mem_powersetCard.mp hU
  have hh : (ends (2*i) U).card ≤ 2*j := (card_union_le _ _).trans
    ((Nat.add_le_add (le_refl _) card_image_le).trans (by omega))
  have hs : i ∉ ends (2*i) U := by
    intro hi
    rcases mem_union.mp hi with h|h
    · have := mem_range.mp (hu h)
      omega
    obtain ⟨x,hx,he⟩ := mem_image.mp h
    have := mem_range.mp (hu hx)
    omega
  rw [hm _ (insert_subset (mem_range.mpr (by omega)) (ends_range hn hu))
    ((card_insert_le _ _).trans (by omega)),prod_insert hs,ends_prod hu]
  rfl

lemma low_intensity (hn : 2*i < N) (hv : v.On (Budget 8 (2*i) N))
    (hm : matchD 7 a (range N) v) (hp : a.p i ≠ 0)
    (hx : ∀ j ∈ slots (2*i), a.prob (2*i) j ≤ 1/1000) :
    a.total (2*i) ≤ 11/10 := by
  have hh : Cubic.moment a 3 (2*i) ≤ Cubic.moment a 2 (2*i) := by
    apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (a.pos i) (Ne.symm hp))
    rw [← center_fall hn hm 3 (by decide),← center_fall hn hm 2 (by decide)]
    apply hv.mono
    intro F hF
    by_cases h : i ∈ F
    · have ht := hF.2
      have hd : Moment.diag (2*i) F = 1 := by simp [Moment.diag,h]
      rw [ordered,hd] at ht
      have hh : count (2*i) F ≤ 3 := by omega
      interval_cases count (2*i) F <;> norm_num [query,h,fall,Nat.descFactorial]
    simp [query,h]
  have h₁ := (a.fac_sandwich (subset_refl (range (2*i+1))) 1 hx).1
  have h₂ := (a.fac_sandwich (subset_refl (range (2*i+1))) 2 hx).1
  change (a.total (2*i)-(1:ℕ)*(1/1000:ℝ)) * Cubic.moment a 1 (2*i) ≤ Cubic.moment a 2 (2*i) at h₁
  rw [Cubic.moment_one] at h₁
  by_contra! h
  have hf : 0 < Cubic.moment a 2 (2*i) := lt_of_lt_of_le
    (mul_pos (by push_cast; linarith) (by linarith)) h₁
  change (a.total (2*i)-(2:ℕ)*(1/1000:ℝ)) * Cubic.moment a 2 (2*i) ≤ Cubic.moment a 3 (2*i) at h₂
  have := le_of_mul_le_mul_right ((h₂.trans hh).trans_eq (one_mul _).symm) hf
  push_cast at this
  linarith

lemma high_intensity (hn : 2*i < N) (hv : v.On (Budget 8 (2*i) N))
    (hm : matchD 7 a (range N) v) (hp : a.p i ≤ 1/1000)
    (hx : ∀ j ∈ slots (2*i), a.prob (2*i) j ≤ 1/1000)
    (he : v.E (Exposure.miss (2*i)) ≤ 1/8) :
    11/10 < a.total (2*i) := by
  let f (j : ℕ) (F : Bits) := fall j (count (2*i) F)
  have hh : v.E (f 2 - (4:ℝ) • f 1 + (fun _ => 4)) ≤
      v.E ((4:ℝ) • (Exposure.miss (2*i) + query {i})) := by
    apply hv.mono
    intro F hF
    have ht := hF.2
    rw [ordered] at ht
    have hc : count (2*i) F ≤ 4 := by omega
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Exposure.miss,ordered,f,query,
      singleton_subset_iff,Moment.diag]
    have h₁ : 2*i/2 = i := by omega
    have h₂ : (2*i)%2 = 0 := by omega
    by_cases hi : i ∈ F <;> interval_cases count (2*i) F <;>
      norm_num [h₁,h₂,hi,fall,Nat.descFactorial]
  have hi : v.E (query {i}) = a.p i := by
    rw [hm _ (singleton_subset_iff.mpr (mem_range.mpr (by omega))) (by simp),prod_singleton]
  simp only [map_add,map_sub,map_smul,smul_eq_mul,v.const,hi,f,
    vertex_fall hn hm 2 (by decide),vertex_fall hn hm 1 (by decide),Cubic.moment_one] at hh
  have h₁ := (a.fac_sandwich (subset_refl (range (2*i+1))) 1 hx).1
  change (a.total (2*i)-(1:ℕ)*(1/1000:ℝ)) * Cubic.moment a 1 (2*i) ≤ Cubic.moment a 2 (2*i) at h₁
  rw [Cubic.moment_one] at h₁
  push_cast at h₁
  nlinarith [sq_nonneg (a.total (2*i)-11/10)]

/-- A nonzero diagonal marginal has a pointwise price. -/
theorem pointwise (hn : 2*i < N) (hv : v.On (Budget 8 (2*i) N))
    (hm : matchD 7 a (range N) v) (hp : a.p i ≠ 0) (hs : a.p i ≤ 1/1000)
    (hx : ∀ j ∈ slots (2*i), a.prob (2*i) j ≤ 1/1000) :
    1/8 < v.E (Exposure.miss (2*i)) :=
  lt_of_not_ge fun he =>
    (high_intensity hn hv hm hs hx he).not_ge (low_intensity hn hv hm hp hx)

/-- The distinction between a Cesàro allowance and a single
pointwise late-target allowance really occurs, already at cap eight. -/
theorem not_local : ¬Local 7 8 := by
  intro h
  obtain ⟨b,e,z,hz,hb,he,hs⟩ := h (1/8) (by norm_num)
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    ((Cubic.small_late hb).and ((he.eventually_le_const hz).and
      (hb.eventually_le_const (by norm_num : (0:ℝ) < 1/1000))))
  have hh (i : ℕ) (hi : M ≤ i) : 11/10 < b.total (2*i) ∧ b.p i = 0 := by
    obtain ⟨v,hv,hm,hw⟩ := hs (2*i) (2*i+1)
    have hx := (hM (2*i) (by omega)).1
    have hu := (hM i hi).2.2
    have hj := (hw (Nat.lt_succ_self _)).trans (hM (2*i) (by omega)).2.1
    exact ⟨high_intensity (Nat.lt_succ_self _) hv hm hu hx hj,
      by_contra fun hp => hj.not_gt (pointwise (Nat.lt_succ_self _) hv hm hp hu hx)⟩
  have ht : b.total (2*M) = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [slots,mem_range] at hj
    rw [Coin.prob,(hh (2*M-j) (by omega)).2,mul_zero]
  linarith only [ht,(hh M le_rfl).1]

end Erdos749.Moment.Prism
