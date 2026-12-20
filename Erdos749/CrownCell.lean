import Erdos749.CrownDemand

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Crown

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


lemma flat (hi : i ∈ D) (hb : i ∉ B)
    (hu : ∀ j ∈ D, j ≠ i → i+j ∉ T) (F : V) :
    Apex.diff ∅ D (cell T B F) = 0 := by
  apply Apex.diff_flat hi
  intro G hg
  rw [empty_union] at hg
  have he : view T B (insert i G) = view T B G := by
    refine view_eq.mpr ⟨?_,?_⟩
    · ext j
      simp only [mem_inter,mem_insert]
      grind
    intro n hn
    refine Subset.antisymm ?_ (hits_grow (subset_insert _ _) _)
    intro j hj
    obtain ⟨hj,h1,h2⟩ := mem_filter.mp hj
    have hh : j < (n+1)/2 := mem_range.mp hj
    have he : j ≠ i := by
      intro he
      exact hu (n-j) (insert_subset hi hg h2) (by omega) (by rwa [show i+(n-j)=n by omega])
    have he' : n-j ≠ i := by
      intro he'
      exact hu j (insert_subset hi hg h1) he (by rwa [show i+j=n by omega])
    exact mem_filter.mpr ⟨hj,(mem_insert.mp h1).resolve_left he,
      (mem_insert.mp h2).resolve_left he'⟩
  simp only [cell,he]

lemma needed (h : Apex.diff ∅ D (cell T B F) ≠ 0) :
    baseSet T B F ⊆ D ∧ Demand T B (baseSet T B F) (D \ baseSet T B F) := by
  have hx : baseSet T B F ⊆ D := by
    by_contra hn
    apply h
    rw [cell_formula]
    refine sum_eq_zero fun G hg => ?_
    have he : ¬ State T (baseSet T B F) (∅ ∪ G) := by
      rw [empty_union]
      exact fun he => hn (he.1.trans (mem_powerset.mp hg))
    simp only [atom,he,false_and,ite_false,mul_zero]
  refine ⟨hx,fun i hi => ?_⟩
  rw [union_sdiff_of_subset hx]
  by_contra! hh
  exact h (flat (mem_sdiff.mp hi).1 hh.1 hh.2 F)

lemma diff_bound (hc : D.card = 12) (T B F) :
    |Apex.diff ∅ D (cell T B F)| ≤ 4096 := by
  change |∑ Z ∈ D.powerset, (-1:ℝ)^Z.card * cell T B F (∅ ∪ Z)| ≤ _
  apply (abs_sum_le_sum_abs _ _).trans
  have he (Z) (_ : Z ∈ D.powerset) :
      |(-1:ℝ)^Z.card * cell T B F (∅ ∪ Z)| ≤ 1 := by
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,cell]
    split <;> norm_num
  apply (sum_le_card_nsmul _ _ _ he).trans
  norm_num [card_powerset,hc]

lemma patch_none (a : Coin) (S) (hc : 12 < (baseSet T B F).card) :
    patch a S (cell T B F) = 0 := by
  rw [patch_eval]
  refine sum_eq_zero fun D hd => ?_
  have he : Apex.diff ∅ D (cell T B F) = 0 := by
    by_contra he
    exact hc.not_ge ((card_le_card (needed he).1).trans_eq (panel_iff.mp hd).2.1)
  rw [he,mul_zero]

lemma patch_bound (h : Sparse a δ σ) (hu : σ ≤ 1) (ht : T.card ≤ s)
    (hb : B.card*σ ≤ 1) (S F : V) :
    |patch a S (cell T B F)| ≤
      2^154 * (2^12)^s * σ^2 * wt a (baseSet T B F) := by
  let X := baseSet T B F
  have hn := wt_pos a X
  by_cases hx : X.card ≤ 12
  swap
  · rw [patch_none a S (show 12 < X.card by omega),abs_zero]
    exact mul_nonneg (by positivity) hn
  let C := (panels S).filter fun D => Apex.diff ∅ D (cell T B F) ≠ 0
  have he : ∀ D ∈ C, X ⊆ D := fun _ hd => (needed (mem_filter.mp hd).2).1
  have hh : weightSum a C ≤ wt a X * (128*(s+1:ℝ))^12 := by
    rw [Sextet.slice a he]
    apply mul_le_mul_of_nonneg_left _ hn
    apply demand_price (P := X) h hu ht hb (by omega)
    intro Z hz
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hz
    exact ⟨(needed (mem_filter.mp hd).2).2,
      (card_le_card sdiff_subset).trans_eq (panel_iff.mp (mem_filter.mp hd).1).2.1⟩
  have hg (D) (hd : D ∈ C) :
      |wt a D*toll a D*Apex.diff ∅ D (cell T B F)| ≤
        wt a D * (10^17*σ^2*4096) := by
    have hc := (panel_iff.mp (mem_filter.mp hd).1).2.1
    rw [abs_mul,abs_of_nonneg (mul_nonneg (wt_pos a D) (toll_nn a D)),mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (toll_bound h.pointwise hc)
      (diff_bound hc _ _ _) (abs_nonneg _) (by positivity)) (wt_pos a D)
  rw [patch_eval,← sum_filter_of_ne (p := fun D => Apex.diff ∅ D (cell T B F) ≠ 0)
    (fun _ _ h' => right_ne_zero_of_mul h')]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum hg).trans
  rw [← Finset.sum_mul]
  apply (mul_le_mul_of_nonneg_right hh (by positivity)).trans
  have hk : (s+1:ℝ) ≤ 2^s := by exact_mod_cast Nat.lt_two_pow_self (n := s)
  have hl : (s+1:ℝ)^12 ≤ (2^12)^s := by
    rw [← pow_mul,mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hk _
  rw [mul_pow]
  calc
    _ = (128^12*10^17*4096:ℝ)*(s+1:ℝ)^12 * σ^2 * wt a X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul (by norm_num) hl (by positivity) (by positivity)) (sq_nonneg _)) hn

end Erdos749.Moment.Crown
