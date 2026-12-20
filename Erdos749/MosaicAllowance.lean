import Erdos749.MosaicExtras

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Mosaic

open Quint
variable {X Y S T A U : V} {n i j m R : ℕ} {a : Coin} {δ ε : ℝ} {B : Finset V}

lemma spare_allow (h : Control a δ ε) (hx : X.card ≤ 10)
    (hb : ∀ F ∈ B, spare X F) : ∑ F ∈ B, wt a F ≤ 200 := by
  choose! f hf hg using hb
  rw [← sum_fiberwise_of_maps_to hf]
  have he (m) : ∑ F ∈ B with f F = m, wt a F ≤ 2 := by
    refine le_trans (solo (n := m) ?_) (h.uniform m)
    intro F hF
    obtain ⟨hb,rfl⟩ := mem_filter.mp hF
    exact hg F hb
  apply (sum_le_sum fun m _ => he m).trans
  rw [sum_const,nsmul_eq_mul]
  linarith only [show ((values X).card:ℝ) ≤ 100 by exact_mod_cast count_values hx]

lemma cheap_allow (h : Control a δ ε) (hx : X.card ≤ 10)
    (hb : ∀ F ∈ B, F ⊆ menu X ∧ F.card ≤ 2 ∧ F ≠ ∅) :
    ∑ F ∈ B, wt a F ≤ 1 := by
  have hc : B ⊆ ((menu X) ×ˢ (menu X)).image (fun p => ({p.1,p.2}:V)) := by
    intro F hF
    obtain ⟨hs,hm,hg⟩ := hb F hF
    have hh := card_pos.mpr (nonempty_iff_ne_empty.mpr hg)
    rcases (show F.card = 1 ∨ F.card = 2 by omega) with he|he
    · obtain ⟨i,rfl⟩ := card_eq_one.mp he
      have hi := hs (mem_singleton_self _)
      exact mem_image.mpr ⟨(i,i),mem_product.mpr ⟨hi,hi⟩,by simp⟩
    obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp he
    exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hs (mem_insert_self _ _),
      hs (mem_insert_of_mem (mem_singleton_self _))⟩,rfl⟩
  have hp : (B.card:ℝ) ≤ 1110*1110 := by
    have he := (card_le_card hc).trans card_image_le
    rw [card_product] at he
    exact_mod_cast he.trans (Nat.mul_le_mul (count_menu hx) (count_menu hx))
  have he (F) (hF : F ∈ B) : wt a F ≤ ε := by
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr (hb _ hF).2.2
    exact (per_item a hi).trans (h.point i)
  apply (sum_le_card_nsmul B (wt a) _ he).trans
  rw [nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right hp h.positive.le,h.margin,h.small,h.pos,h.positive]

lemma one_allow (h : Control a δ ε) (hx : X.card ≤ 10)
    (hb : ∀ F ∈ B, cover (X ∪ F) ∧ F.card = 1) :
    ∑ F ∈ B, wt a F ≤ 1110*ε := by
  have hc : B ⊆ (menu X).powersetCard 1 := by
    intro F hF
    obtain ⟨hh,hg⟩ := hb _ hF
    refine mem_powersetCard.mpr ⟨(listed hh (by omega)).resolve_right ?_,hg⟩
    rintro ⟨_,_,_,hc⟩
    omega
  have hp := card_le_card hc
  rw [card_powersetCard,Nat.choose_one_right] at hp
  have he (F) (hF : F ∈ B) : wt a F ≤ ε := by
    obtain ⟨i,hi⟩ := card_pos.mp (by rw [(hb _ hF).2];decide : 0 < F.card)
    exact (per_item a hi).trans (h.point i)
  apply (sum_le_card_nsmul B (wt a) _ he).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp.trans (count_menu hx)) h.positive.le

lemma extra_allow (h : Control a δ ε) (hx : X.card ≤ 10)
    (hb : ∀ F ∈ B, cover (X ∪ F) ∧ F.card ≤ 2) :
    ∑ F ∈ B, wt a F ≤ 202 := by
  rw [← sum_filter_add_sum_filter_not B (spare X)]
  refine le_trans (add_le_add (spare_allow h hx fun _ hf => (mem_filter.mp hf).2) ?_)
    (show (200:ℝ)+2 ≤ 202 by norm_num)
  rw [← sum_filter_add_sum_filter_not _ (· = ∅)]
  apply le_trans _ (show (1:ℝ)+1 ≤ 2 by norm_num)
  apply add_le_add
  · have hs : ((B.filter fun F => ¬spare X F).filter (· = ∅)) ⊆ ({∅}:Finset V) :=
      fun _ hh => mem_singleton.mpr (mem_filter.mp hh).2
    simpa [wt] using sum_le_sum_of_subset_of_nonneg hs (fun F _ _ => wt_pos a F)
  refine cheap_allow h hx fun F hF => ?_
  obtain ⟨hF,hg⟩ := mem_filter.mp hF
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hF
  obtain ⟨he,hc⟩ := hb _ h₁
  exact ⟨(listed he hc).resolve_right h₂,hc,hg⟩

end Erdos749.Moment.Mosaic
