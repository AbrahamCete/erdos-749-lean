import Erdos749.MarkedLaw

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Cubic
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Marked

/-! Convergence of elementary symmetric polynomials survives erasing a
bounded, arbitrary, target-dependent list of hits. -/

variable {q : Seq} {B S : Finset ℕ} {u : ℝ}

lemma elem_pos (hq : ∀ i, 0 ≤ q i) (B j) : 0 ≤ elem q B j :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => hq _

lemma elem_mono (hq : ∀ i, 0 ≤ q i) (hs : S ⊆ B) (j) : elem q S j ≤ elem q B j :=
  sum_le_sum_of_subset_of_nonneg (powersetCard_mono hs)
    fun _ _ _ => prod_nonneg fun _ _ => hq _

lemma erase_one (hq : ∀ i, 0 ≤ q i) (B : Finset ℕ) (i j) :
    elem q B (j+1) ≤ elem q (B.erase i) (j+1) + q i * elem q B j := by
  let f := fun T : Finset ℕ => ∏ i ∈ T, q i
  have he : (powersetCard (j+1) B).filter (fun T => i ∉ T) =
      powersetCard (j+1) (B.erase i) := by
    ext T
    simp only [mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨hs,hc⟩,hh⟩
      exact ⟨fun x hx => mem_erase.mpr ⟨fun he => hh (he ▸ hx),hs hx⟩,hc⟩
    · rintro ⟨hs,hc⟩
      exact ⟨⟨hs.trans (erase_subset _ _),hc⟩,fun h => (mem_erase.mp (hs h)).1 rfl⟩
  have hh := sum_filter_add_sum_filter_not (powersetCard (j+1) B) (fun T => i ∈ T) f
  rw [he,add_comm] at hh
  unfold elem
  rw [← hh,Finset.mul_sum]
  refine add_le_add_right ?_ _
  refine sum_le_sum_of_injOn (fun T => T.erase i) ?_ ?_ ?_ ?_
  · intro T ht V hv he
    change T.erase i = V.erase i at he
    rw [← insert_erase (mem_filter.mp ht).2,← insert_erase (mem_filter.mp hv).2,he]
  · refine image_subset_iff.mpr fun T ht => ?_
    obtain ⟨h,h'⟩ := mem_filter.mp ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨(erase_subset i _).trans hs,by rw [card_erase_of_mem h',hc]; rfl⟩
  · intro T ht
    exact (mul_prod_erase T q (mem_filter.mp ht).2).symm.le
  · exact fun _ _ _ => mul_nonneg (hq i) (prod_nonneg fun _ _ => hq _)

lemma erase_many (hq : ∀ i, 0 ≤ q i) (B S : Finset ℕ) (j) :
    elem q B (j+1) ≤ elem q (B \ S) (j+1) + (∑ i ∈ S, q i)*elem q B j := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sdiff_insert,sum_insert hi]
    have he := erase_one hq (B \ S) i j
    have hh := mul_le_mul_of_nonneg_left (elem_mono hq (sdiff_subset (s := B) (t := S)) j) (hq i)
    linarith only [ih,he,hh]

def limitE (u : ℝ) (j : ℕ) := u^j / (j.factorial:ℝ)

lemma full_limit (hu : 0 ≤ u) (j) :
    Tendsto (fun n => elem ((profile u).prob n) (slots n) j) atTop (𝓝 (limitE u j)) := by
  have hh := (factorial_limit hu j).div_const (j.factorial:ℝ)
  refine hh.congr fun n => ?_
  change Cubic.moment (profile u) j n / _ = _
  rw [elem_eq,mul_div_cancel_left₀ _ (by positivity)]

lemma erased_limit (hu : 0 ≤ u) {D : ℕ → Finset ℕ} (hD : ∀ n, D n ⊆ slots n)
    (hc : ∀ n, (D n).card ≤ 5) (j) :
    Tendsto (fun n => elem ((profile u).prob n) (slots n \ D n) j) atTop
      (𝓝 (limitE u j)) := by
  cases j with
  | zero => simp [elem,limitE]
  | succ j =>
    have ht : Tendsto (fun n => ∑ i ∈ D n, (profile u).prob n i) atTop (𝓝 0) := by
      have hh := central_half_zero.const_mul (5*(2*u))
      rw [mul_zero] at hh
      refine squeeze_zero (fun n => sum_nonneg fun _ _ => Coin.prob_pos _ _ _) ?_ hh
      intro n
      have he := sum_le_card_nsmul (D n) ((profile u).prob n) (2*u*central (n/2))
        (fun i hi => profile_small hu n i (hD n hi))
      rw [nsmul_eq_mul] at he
      rw [mul_assoc]
      exact he.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc n)
        (mul_nonneg (by positivity) (central_pos _).le))
    have hh := (full_limit hu (j+1)).sub (ht.mul (full_limit hu j))
    rw [zero_mul,sub_zero] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hh (full_limit hu _)
      (fun n => sub_le_iff_le_add.mpr (erase_many ((profile u).prob_pos _) _ _ _))
      fun n => elem_mono ((profile u).prob_pos _) sdiff_subset _

end Erdos749.Moment.Marked
