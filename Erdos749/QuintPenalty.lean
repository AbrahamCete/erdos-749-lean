import Erdos749.QuintShadow

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Quint

variable {X Y S T A : V} {n i : ℕ} {a : Coin} {δ ε : ℝ} {B : Finset V}

def External (X Y : V) := Disjoint X Y ∧ (X ∪ Y).card = 10 ∧
  ∃ i ∈ Y, Mirror ((X ∪ Y).erase i) ∧ i ∈ shadow ((X ∪ Y).erase i)

lemma outer_cost (h : Control a δ ε) (hx : X.card ≤ 5) (ha : wt a X ≠ 0)
    (hs : ∀ Y ∈ B, Y.card ≤ 5) (hb : ∀ Y ∈ B, External X Y) :
    ∑ Y ∈ B, pay a δ X Y ≤ 583200*ε := by
  let g (Y : V) := fun i => i ∈ Y ∧ Mirror ((X ∪ Y).erase i) ∧ i ∈ shadow ((X ∪ Y).erase i)
  have ex (Y) : ∃ i, Y ∈ B → g Y i := by
    by_cases hy : Y ∈ B
    · obtain ⟨i,q⟩ := (hb _ hy).2.2
      exact ⟨i,fun _ => q⟩
    exact ⟨0,fun h => (hy h).elim⟩
  choose v hv using ex
  let t (Y : V) := Y.erase (v Y)
  let C := B.image t
  have he (Y) (hy : Y ∈ B) : X ∪ t Y = (X ∪ Y).erase (v Y) := by
    have hh := disjoint_left.mp (hb Y hy).1
    have hg : v Y ∉ X := fun hi => hh hi (hv _ hy).1
    ext j
    by_cases g : j = v Y
    · simp [t,g,hg]
    · simp [t,g]
  have hr (U) (hu : U ∈ C) : Rest X U ∧ (X ∪ U).card = 9 := by
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hu
    have hd := Disjoint.mono_right (show t Y ⊆ Y from erase_subset _ _) (hb _ hy).1
    have hc : (X ∪ t Y).card = 9 := by
      rw [he Y hy,card_erase_of_mem (mem_union_right _ (hv Y hy).1),(hb Y hy).2.1]
    have hh := hc
    rw [card_union_of_disjoint hd] at hh
    refine ⟨⟨hd,?_,by omega,by rw [he Y hy];exact (hv Y hy).2.1,?_⟩,hc⟩
    · exact (card_le_card (erase_subset _ _)).trans (hs _ hy)
    · rintro ⟨_,h₁,h₂⟩
      have := h₁.2
      have := h₂.2
      omega
  have hf (U) (hu : U ∈ C) :
      ∑ Y ∈ B with t Y = U, pay a δ X Y ≤ 1458*wt a U := by
    let D := B.filter fun Y => t Y = U
    have hb' (Y) (hy : Y ∈ D) := (mem_filter.mp hy).1
    have hz (Y) (hy : Y ∈ D) : t Y = U := (mem_filter.mp hy).2
    have hg (Y) (hy : Y ∈ D) : v Y ∈ shadow (X ∪ U) := by
      rw [← hz Y hy,he Y (hb' Y hy)]
      exact (hv Y (hb' Y hy)).2.2
    have hr' (Y) (hy : Y ∈ D) : insert (v Y) U = Y := by
      rw [← hz Y hy]; exact insert_erase (hv Y (hb' Y hy)).1
    have hc : D.card ≤ 1458 :=
      (card_le_card_of_injOn v hg (fun Y hY Z hZ hv' =>
        by rw [← hr' Y hY,← hr' Z hZ,hv'])).trans (shadow_size (hr U hu).2)
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (show (D.card:ℝ) ≤ 1458 by exact_mod_cast hc) (wt_pos a U))
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro Y hy
    apply (pay_le h X Y).trans
    apply down
    rw [← hz Y hy]
    exact fun _ h' => mem_sdiff.mpr ⟨(mem_erase.mp h').2,
      fun g => disjoint_left.mp (hb Y (hb' Y hy)).1 g (mem_erase.mp h').2⟩
  have hC (Y) (hy : Y ∈ B) : t Y ∈ C := mem_image_of_mem _ hy
  rw [← sum_fiberwise_of_maps_to hC]
  apply (sum_le_sum hf).trans
  rw [← Finset.mul_sum]
  linarith only [residual (B := C) h hx ha (fun U hu => (hr U hu).1)]


def surcharge (a : Coin) (δ : ℝ) (X Y : V) := pay a δ X Y * |fine (X ∪ Y)|

lemma tiny_fines (h : Control a δ ε) (hx : X.card ≤ 5) (ha : wt a X ≠ 0)
    (hb : ∀ Y ∈ B, Y.card ≤ 5) : ∑ Y ∈ B, surcharge a δ X Y ≤ δ^2 := by
  let extFee := fun Y => if External X Y then pay a δ X Y else 0
  have he (Y) : 0 ≤ extFee Y := by
    unfold extFee
    split
    · exact pay_pos h X Y
    · exact le_rfl
  have ht (Y i) : 0 ≤ loose_fee a δ (X.erase i) X Y := by
    unfold loose_fee
    split
    · exact pay_pos h X Y
    · exact le_rfl
  have price (Y) (hy : Y ∈ B) :
      surcharge a δ X Y ≤ 1100000000*(extFee Y + ∑ i ∈ X, loose_fee a δ (X.erase i) X Y) := by
    unfold surcharge
    have hg := sum_nonneg (s := X) (fun i _ => ht Y i)
    by_cases hz : fine (X ∪ Y) = 0
    · rw [hz,abs_zero,mul_zero]
      exact mul_nonneg (by norm_num) (add_nonneg (he _) hg)
    apply (mul_le_mul_of_nonneg_left (fine_bound _) (pay_pos h X Y)).trans
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    obtain ⟨hc,i,hi,hm,hw⟩ := fine_cases hz
    have hh := hb Y hy
    have hd : Disjoint X Y := card_union_eq_card_add_card.mp (by
      have := card_union_le X Y; omega)
    rcases mem_union.mp hi with h₁|h₂
    · have hn := disjoint_left.mp hd h₁
      have hr : Rest (X.erase i) (tail X Y) := by
        have h₃ : tail X Y = Y := sdiff_eq_self_of_disjoint hd.symm
        have hu : X.erase i ∪ Y = (X ∪ Y).erase i := by
          ext j
          by_cases h' : j = i
          · simp [h',hn]
          · simp [h']
        have hq := card_union_le X Y
        rw [h₃]
        refine ⟨hd.mono_left (erase_subset _ _),hh,?_,hu.symm ▸ hm,?_⟩
        · rw [card_erase_of_mem h₁];omega
        · rintro ⟨_,_,g⟩
          have := g.2
          omega
      apply le_add_of_nonneg_of_le (he Y)
      have hd' := single_le_sum (f := fun i => loose_fee a δ (X.erase i) X Y)
        (fun i _ => ht Y i) h₁
      rw [loose_fee,ite_eq_left hr] at hd'
      exact hd'
    · apply le_add_of_le_of_nonneg _ hg
      exact (ite_eq_left (show External X Y from ⟨hd,hc,i,h₂,hm,hw⟩)).symm.le
  apply (sum_le_sum price).trans
  rw [← Finset.mul_sum,sum_add_distrib,sum_comm (s := B) (t := X)]
  have he' : ∑ Y ∈ B, extFee Y ≤ 583200*ε := by
    unfold extFee
    rw [← sum_filter]
    exact outer_cost h hx ha (fun _ hy => hb _ (mem_filter.mp hy).1)
      (fun _ hy => (mem_filter.mp hy).2)
  have he (i) : wt a (X.erase i) ≠ 0 :=
    ne_of_gt ((lt_of_le_of_ne (wt_pos a X) ha.symm).trans_le (down a (erase_subset _ _)))
  have ht' := sum_le_sum (s := X) fun i _ =>
    loose_cost (B := B) h hx ((card_le_card (erase_subset i X)).trans hx) (he i)
  rw [sum_const,nsmul_eq_mul] at ht'
  have hs : (X.card:ℝ) ≤ 5 := by exact_mod_cast hx
  have hm := ht'.trans (mul_le_mul_of_nonneg_right hs (by linarith [h.positive]))
  linarith only [hm,he',h.margin,h.positive]

end Erdos749.Moment.Quint
