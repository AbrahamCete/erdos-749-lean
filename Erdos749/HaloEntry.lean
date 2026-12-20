import Erdos749.HaloInsert

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Halo

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}
  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}
  {e f W G₀ X₀ Y₀ : V} {u v t : ℕ}

lemma seven_five (a : Coin) (hr : 12 ≤ R) (hx : X ⊆ S) (hy : Y ⊆ S)
    (hX : X.card ≤ 7) (hY : Y.card ≤ 5) :
    |matrix a R S X Y| ≤ 262144 * wt a (X ∪ Y) := by
  have hc : (X ∪ Y).card ≤ 12 := (card_union_le _ _).trans (Nat.add_le_add hX hY)
  rw [row a hx hy (hc.trans hr),abs_mul,abs_of_nonneg (wt_pos a _),mul_comm]
  apply mul_le_mul_of_nonneg_right _ (wt_pos a _)
  apply (Quint.ceiling (M := 4096) (fun J => ?_)).trans
  · have h1 := six_count ((card_le_card (inter_subset_right (s₁ := X) (s₂ := Y))).trans
      (hY.trans (by decide)))
    rw [card_powerset] at h1
    unfold shared
    have hh : (↑(2 ^ (X ∩ Y).card : ℕ) : ℝ) ≤ 64 := by exact_mod_cast h1
    linarith
  rw [abs_mul]
  exact (mul_le_mul (bargain_bound a _ _)
    (signed_twelve ((card_le_card sdiff_subset).trans hc))
    (abs_nonneg _) zero_le_one).trans (by norm_num)

lemma ink_price (a : Coin) (hr : 12 ≤ R) (hs : range N ⊆ S) (hc : Chip n e) (he : e ⊆ S)
    (hx : X ∈ short N) (hy : Y ∈ short N) :
    |ink a R S e X Y| ≤ 1048576 * wt a (X ∪ e) * wt a (Y \ (X ∪ e)) := by
  rw [ink_eq,abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (take_bound _ _ _)).trans
  apply (abs_sum_le_sum_abs _ _).trans
  have hh (f) (hf : f ∈ e.powerset) :
      |wt a (e \ f) * matrix a R S (X \ e ∪ f) Y| ≤ 262144 * wt a (X ∪ e ∪ Y) := by
    have hf := mem_powerset.mp hf
    rw [abs_mul,abs_of_nonneg (wt_pos a _)]
    apply (mul_le_mul_of_nonneg_left (seven_five a hr (chip_in hx hs he hf)
      ((short_iff.mp hy).1.trans hs) (chip_card hx hc hf) (short_iff.mp hy).2) (wt_pos a _)).trans
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (combine _ _ _).trans
    apply wt_shrink
    intro i hi
    simp only [mem_union,Finset.mem_sdiff] at hi ⊢
    tauto
  apply (sum_le_card_nsmul _ _ _ hh).trans
  rw [nsmul_eq_mul]
  have h4 : (e.powerset.card:ℝ) ≤ 4 := by
    rw [card_powerset]
    exact_mod_cast (show 2^e.card ≤ 4 from Nat.pow_le_pow_right (by decide) hc.small)
  apply (mul_le_mul_of_nonneg_right h4 (mul_nonneg (by norm_num) (wt_pos a _))).trans
  rw [wt_tail]
  unfold tail
  exact le_of_eq (by ring)

lemma cheap_row (a : Coin) (hr : 12 ≤ R) (hs : range N ⊆ S) (hc : Chip n e) (he : e ⊆ S)
    (hx : X ∈ short N) (hg : G ⊆ short N) :
    ∑ Y ∈ G, |ink a R S e X Y| ≤
      134217728 * wt a (X ∪ e) * weightSum a (G.image (· \ (X ∪ e))) := by
  have hf : ∀ Y ∈ G, Y \ (X ∪ e) ∈ G.image (· \ (X ∪ e)) := fun _ h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to hf,weightSum,mul_sum]
  refine sum_le_sum fun D _ => ?_
  have h7 : (X ∪ e).powerset.card ≤ 128 := by
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) ((card_union_le _ _).trans
      (Nat.add_le_add (short_iff.mp hx).2 hc.small))
  have hd := (diff_fibre G (X ∪ e) D).trans h7
  calc
    _ ≤ ∑ _Y ∈ G with _Y \ (X ∪ e) = D, 1048576 * wt a (X ∪ e) * wt a D := by
      refine sum_le_sum fun Y hY => ?_
      obtain ⟨hy,hu⟩ := mem_filter.mp hY
      simpa only [hu] using ink_price a hr hs hc he hx (hg hy)
    _ ≤ 128 * (1048576 * wt a (X ∪ e) * wt a D) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by
        have := wt_pos a (X ∪ e); have := wt_pos a D; positivity)
    _ = _ := by ring

lemma invoice (h : Capacity a N σ ρ K Ω) (hr : 12 ≤ R) (hs : range N ⊆ S)
    (hc : Chip n e) (he : e ⊆ S) (hx : X ∈ short N) (hg : G ⊆ short N)
    (hk : κ = ρ ∧ (∀ Y ∈ G, Burn (stem n X e) (Y \ (X ∪ e))) ∨ κ = 1) :
    ∑ Y ∈ G, |ink a R S e X Y| ≤ 134217728 * wt a (X ∪ e) * (κ*K^6) := by
  let F := G.filter fun Y => ink a R S e X Y ≠ 0
  have hh : F ⊆ short N := (filter_subset _ _).trans hg
  have hG : (∑ Y ∈ G, |ink a R S e X Y|) = ∑ Y ∈ F, |ink a R S e X Y| := by
    exact (sum_subset (filter_subset _ _) fun i hi hu =>
      abs_eq_zero.mpr (by by_contra ht; exact hu (mem_filter.mpr ⟨hi,ht⟩))).symm
  have hb : Series a (stem n X e) N 6 (F.image (· \ (X ∪ e))) := by
    intro D hd
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hd
    have h5 := (card_le_card (sdiff_subset (s:=Y) (t:=X ∪ e))).trans (short_iff.mp (hh hy)).2
    have hv := (ink_links hr hs hc he hx (hh hy) (mem_filter.mp hy).2).seen
    rw [diff] at hv
    have hv' : Visible (stem n X e) (Y \ (X ∪ e)) := by
      intro i hi
      obtain ⟨U,m,hu,hw⟩ := hv _ hi
      exact ⟨U,m,hu,hw.inside.trans (union_subset_union (stem_in _ _ _) (subset_refl _)),
        hw.sym,hw.big⟩
    exact ⟨visible_sweep a hv' (mild_of_short h5) (sdiff_subset.trans (short_iff.mp (hh hy)).1),
      h5.trans (by decide)⟩
  have hp := stem_size hc (short_iff.mp hx).2
  rw [hG]
  apply (cheap_row a hr hs hc he hx hh).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (wt_pos a _))
  rcases hk with ⟨rfl,hk⟩|rfl
  · refine h.burn (by omega) hb (fun D hD => ?_)
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hD
    exact hk _ (mem_filter.mp hY).1
  rw [one_mul]
  exact h.series (by omega) hb

end Erdos749.Moment.Halo
