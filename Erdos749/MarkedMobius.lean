import Erdos749.MarkedLaw

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Cubic
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Marked

/-! Inverting inclusion moments on the Boolean lattice. The expansion
by the number of unmarked extra hits will be used with support ≤ 5. -/

variable {U S T B : Finset ℕ}

lemma interval (h : U ⊆ B) (f : Weights) :
    ∑ S ∈ B.powerset with U ⊆ S, f S = ∑ V ∈ (B \ U).powerset, f (V ∪ U) := by
  refine sum_bij' (fun S _ => S \ U) (fun V _ => V ∪ U) ?_ ?_ ?_ ?_ ?_
  · intro S hs
    exact mem_powerset.mpr (sdiff_subset_sdiff_left _ (mem_powerset.mp (mem_filter.mp hs).1))
  · intro V hv
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset
      ((mem_powerset.mp hv).trans sdiff_subset) h),subset_union_right⟩
  · intro S hs
    exact sdiff_union_of_subset (mem_filter.mp hs).2
  · intro V hv
    exact union_sdiff_cancel_right (Disjoint.mono_left (mem_powerset.mp hv) disjoint_sdiff.symm)
  · intro S hs
    rw [sdiff_union_of_subset (mem_filter.mp hs).2]

lemma cancel (U : Finset ℕ) (ht : T ⊆ B) :
    (∑ S ∈ B.powerset with S ⊆ T ∧ U ⊆ S, (-1:ℝ)^(T.card+S.card)) =
      if U = T then 1 else 0 := by
  have he : B.powerset.filter (fun S => S ⊆ T ∧ U ⊆ S) = T.powerset.filter (U ⊆ ·) := by
    ext S
    simp only [mem_filter,mem_powerset]
    exact ⟨fun h => h.2,fun h => ⟨h.1.trans ht,h⟩⟩
  rw [he]
  by_cases hu : U ⊆ T
  · rw [interval hu]
    calc
      _ = (-1:ℝ)^(T.card+U.card) * ∑ V ∈ (T \ U).powerset, (-1:ℝ)^V.card := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun V hv => ?_
        rw [← pow_add,card_union_of_disjoint
          (Disjoint.mono_left (mem_powerset.mp hv) disjoint_sdiff.symm)]
        congr 1; omega
      _ = _ := by
        have hx : (∑ V ∈ (T \ U).powerset, (-1:ℝ)^V.card) =
            if T \ U = ∅ then 1 else 0 := by
          exact_mod_cast (sum_powerset_neg_one_pow_card (x := T \ U))
        simp only [hx,sdiff_eq_empty_iff_subset]
        split_ifs with h he
        · subst U
          rw [← two_mul,pow_mul]
          norm_num
        · exact (he (Subset.antisymm hu h)).elim
        · subst U; exact (h (subset_refl _)).elim
        · ring
  · have hh : T.powerset.filter (U ⊆ ·) = ∅ := by
      exact filter_eq_empty_iff.mpr fun S hs h => hu (h.trans (mem_powerset.mp hs))
    rw [hh,sum_empty,ite_eq_right (show U ≠ T from fun he => hu (he ▸ subset_refl _))]

def invert (B : Finset ℕ) (f : Weights) (S : Finset ℕ) : ℝ :=
  ∑ T ∈ B.powerset with S ⊆ T, (-1:ℝ)^(T.card+S.card) * f T

lemma marginal (hu : U ⊆ B) (f : Weights) :
    ∑ S ∈ B.powerset, invert B f S * test U S = f U := by
  unfold invert
  simp only [sum_filter,Finset.sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ T ∈ B.powerset, (if U = T then 1 else 0) * f T := by
      refine sum_congr rfl fun T ht => ?_
      rw [← cancel U (mem_powerset.mp ht),sum_filter,Finset.sum_mul]
      refine sum_congr rfl fun S _ => ?_
      simp only [test]
      split_ifs <;> first | tauto | ring
    _ = _ := by simp [ite_mul,mem_powerset.mpr hu]

def entry (q c : Seq) (S : Finset ℕ) := c S.card * ∏ i ∈ S, q i

lemma invert_eq (q c : Seq) (hs : S ⊆ B) :
    invert B (entry q c) S = (∏ i ∈ S, q i) *
      ∑ V ∈ (B \ S).powerset, (-1:ℝ)^V.card * c (V.card+S.card) * ∏ j ∈ V, q j := by
  rw [invert,interval hs,Finset.mul_sum]
  refine sum_congr rfl fun V hv => ?_
  have hd : Disjoint V S := Disjoint.mono_left (mem_powerset.mp hv) disjoint_sdiff.symm
  rw [entry,card_union_of_disjoint hd,prod_union hd,add_assoc,← two_mul,pow_add,pow_mul]
  norm_num
  ring

def coeff (q c : Seq) (B : Finset ℕ) (k : ℕ) :=
  ∑ j ∈ range 6, (-1:ℝ)^j * c (j+k) * elem q B j

lemma truncate (q c : Seq) (B : Finset ℕ) (k : ℕ) (hc : ∀ j > 5, c j = 0) :
    (∑ V ∈ B.powerset, (-1:ℝ)^V.card * c (V.card+k) * ∏ j ∈ V, q j) =
      coeff q c B k := by
  let f := fun j => (-1:ℝ)^j * c (j+k) * elem q B j
  rw [sum_powerset]
  calc
    _ = ∑ j ∈ range (B.card+1), f j := by
      refine sum_congr rfl fun j _ => ?_
      unfold f elem
      rw [Finset.mul_sum]
      exact sum_congr rfl fun V hv => by rw [(mem_powersetCard.mp hv).2]
    _ = ∑ j ∈ range (B.card+6), f j := by
      refine sum_subset (range_mono (by omega)) fun j _ hj => ?_
      rw [mem_range] at hj
      simp [f,elem,powersetCard_eq_empty.mpr (by omega : B.card < j)]
    _ = _ := by
      symm
      refine sum_subset (range_mono (by omega)) fun j _ hj => ?_
      rw [mem_range] at hj
      simp [hc _ (by omega : 5 < j+k)]

lemma invert_coeff (q c : Seq) (hs : S ⊆ B) (hc : ∀ j > 5, c j = 0) :
    invert B (entry q c) S = (∏ i ∈ S, q i) * coeff q c (B \ S) S.card := by
  rw [invert_eq q c hs,truncate q c _ _ hc]

end Erdos749.Moment.Marked
