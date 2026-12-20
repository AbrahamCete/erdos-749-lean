import Erdos749.QuintCross

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Quint

variable {X Y S T A : V} {n i : ℕ} {a : Coin} {δ ε : ℝ} {B : Finset V}

lemma free_pos (h : Control a δ ε) (A X Y) : 0 ≤ loose_fee a δ A X Y := by
  unfold loose_fee
  split
  · exact pay_pos h X Y
  · exact le_rfl

lemma bus_pos (h : Control a δ ε) (X i Y) : 0 ≤ bus a δ X i Y := by
  unfold bus
  split
  · exact pay_pos h X Y
  · exact le_rfl

lemma fee (h : Control a δ ε) (ha : A ⊆ X) (hy : Y.card ≤ 5) {s : ℝ} (hs : |s| ≤ 1) :
    pay a δ X Y * |s * bump (A ∪ tail X Y)| ≤
      (if Main A (tail X Y) then pay a δ X Y else 0)/2 + 1000000*loose_fee a δ A X Y := by
  have hd : Disjoint A (tail X Y) :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 (ha h₁)
  have he := pay_pos h X Y
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hs) he).trans
  split
  next g =>
    obtain ⟨_,f,g⟩ := g
    have hc : (A ∪ tail X Y).card = 8 := by rw [card_union_of_disjoint hd,f.2,g.2]
    have hb : |bump (A ∪ tail X Y)| ≤ 1/2 := by
      rw [bump_eight hc,eight]
      split <;> norm_num
    linarith [free_pos h A X Y,mul_le_mul_of_nonneg_left hb he]
  next g =>
    by_cases hz : bump (A ∪ tail X Y) = 0
    · rw [hz,abs_zero,mul_zero]
      linarith [free_pos h A X Y]
    obtain ⟨hc,_,hm⟩ := bump_mem hz
    rw [card_union_of_disjoint hd] at hc
    have hr : Rest A (tail X Y) :=
      ⟨hd,(card_le_card sdiff_subset).trans hy,hc,hm,g⟩
    rw [loose_fee,ite_eq_left hr]
    linarith [mul_le_mul_of_nonneg_left (bump_bound (A ∪ tail X Y)) he]

lemma tail_add (X Y : V) : X ∪ tail X Y = X ∪ Y := by
  ext i
  by_cases h : i ∈ X <;> simp [h,tail]

lemma prefix_fee (h : Control a δ ε) (X) (hy : Y.card ≤ 5) :
    pay a δ X Y * |bargain a (shared X Y) ∅ * bump ((X ∪ Y) \ ∅)| ≤
      direct a δ X Y/2 + 1000000*loose_fee a δ X X Y := by
  have hg := fee h (subset_refl X) hy (bargain_bound a (shared X Y) ∅)
  rw [tail_add] at hg
  simpa [direct] using hg

lemma back_fee (h : Control a δ ε) (hg : shared X Y = {i}) (hy : Y.card ≤ 5) :
    pay a δ X Y * |bargain a (shared X Y) {i} * bump ((X ∪ Y) \ {i})| ≤
      (∑ j ∈ cores X, bus a δ X j Y)/2 + 1000000*∑ j ∈ X, loose_fee a δ (X.erase j) X Y := by
  have hi : i ∈ X := (mem_inter.mp (show i ∈ shared X Y by rw [hg];simp)).1
  have he : (X ∪ Y) \ {i} = X.erase i ∪ tail X Y := by
    ext j
    by_cases gj : j = i
    · subst j
      simp [hi,tail]
    · by_cases hf : j ∈ X <;> simp [hf,tail,gj]
  rw [he]
  apply (fee h (erase_subset i X) hy (bargain_bound a (shared X Y) {i})).trans
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    split
    next z =>
      have hc : i ∈ cores X := mem_filter.mpr ⟨hi,z.choose,z.choose_spec.1⟩
      have hh := single_le_sum (f := fun j => bus a δ X j Y)
        (fun j _ => bus_pos h X j Y) hc
      rw [bus,ite_eq_left ⟨hg,z⟩] at hh
      exact hh
    · exact sum_nonneg fun j _ => bus_pos h X j Y
  · exact mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun j => loose_fee a δ (X.erase j) X Y)
        (fun _ _ => free_pos h _ _ _) hi) (by norm_num)


lemma balance (h : Control a δ ε) (hx : X.card ≤ 5) (hy : Y.card ≤ 5) :
    pay a δ X Y * |∑ J ∈ (shared X Y).powerset,
      bargain a (shared X Y) J * bump ((X ∪ Y) \ J)| ≤ bills a δ X Y := by
  unfold bills
  have hp := prefix_fee h X hy
  by_cases hu : (shared X Y).card = 1
  · obtain ⟨i,hi⟩ := card_eq_one.mp hu
    have hc : (shared X Y).powerset = {∅,{i}} := by
      ext F
      simp only [hi,mem_powerset,subset_singleton_iff,mem_insert,mem_singleton]
    rw [hc,sum_insert (by simp),sum_singleton]
    apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (pay_pos h X Y)).trans
    rw [mul_add]
    linarith only [hp,back_fee h hi hy]
  · rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
    · have h₁ := sum_nonneg (s := cores X) (fun i _ => bus_pos h X i Y)
      have h₂ := sum_nonneg (s := X) (fun i _ => free_pos h (X.erase i) X Y)
      linarith only [hp,h₁,h₂]
    · intro J hJ hne
      have hh := ((mem_powerset.mp hJ).trans (shared_sub X Y))
      have hc : ((X ∪ Y) \ J).card < 8 := by
        rw [card_sdiff_of_subset hh]
        have hl := card_le_card (mem_powerset.mp hJ)
        have hk := card_union_add_card_inter X Y
        have hj := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
        unfold shared at *
        omega
      rw [bump_small hc,mul_zero]

end Erdos749.Moment.Quint
