import Erdos749.SextetLabel

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Sextet

open Mosaic Quint Localize
variable {P X Y Z D A B U S T F J : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {b c : M} {τ : ℝ}

def six (N : ℕ) := (range N).powerset.filter fun X => X.card ≤ 6

lemma small_iff : X ∈ six N ↔ X ⊆ range N ∧ X.card ≤ 6 := by
  simp [six]

lemma small_sub (hx : X ∈ six N) (hy : Y ⊆ X) : Y ∈ six N :=
  small_iff.mpr ⟨hy.trans (small_iff.mp hx).1,
    (card_le_card hy).trans (small_iff.mp hx).2⟩

lemma both (hx : X ∈ six N) (hy : Y ∈ six N) : (X ∪ Y).card ≤ 12 :=
  (card_union_le _ _).trans (add_le_add (small_iff.mp hx).2 (small_iff.mp hy).2)

lemma reflected_row (hr : 12 ≤ R) (hs : range N ⊆ S)
    (hx : X ∈ six N) (hy : Y ∈ six N) (he : matrix a R S X Y ≠ 0) : Linked X Y := by
  rw [row a ((small_iff.mp hx).1.trans hs) ((small_iff.mp hy).1.trans hs)
    ((both hx hy).trans hr)] at he
  obtain ⟨J,hj,hv⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul he)
  intro i hi
  have hh : i ∈ (X ∪ Y) \ J := by
    refine mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mp hi).1,fun e => ?_⟩
    exact (mem_sdiff.mp hi).2 (mem_inter.mp (mem_powerset.mp hj e)).1
  obtain ⟨U,hu,h1,h2,n,h3⟩ := signed_cover (right_ne_zero_of_mul hv) i hh
  exact ⟨U,n,h1,hu.trans sdiff_subset,h3,h2⟩

lemma symmetric (a : Coin) (R S X Y) : matrix a R S X Y = matrix a R S Y X := by
  rw [matrix,matrix,mul_comm]

lemma signed_twelve (hx : X.card ≤ 12) : |signed X| ≤ 4096 := by
  apply (Quint.ceiling (X := X) (f := fun Y => (-1:ℝ)^(X.card+Y.card)*Mosaic.mass Y)
    (M := 1) (fun Y => ?_)).trans
  · rw [mul_one]
    exact_mod_cast (show 2^X.card ≤ (4096:ℕ) from Nat.pow_le_pow_right (by decide) hx)
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (mass_bounds _).1]
  exact (mass_bounds _).2

lemma six_count (hx : X.card ≤ 6) : X.powerset.card ≤ 64 := by
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide) hx

lemma cash (a : Coin) (hr : 12 ≤ R) (hs : range N ⊆ S)
    (hx : X ∈ six N) (hy : Y ∈ six N) :
    |matrix a R S X Y| ≤ 262144 * wt a X * wt a (Y \ X) := by
  rw [row a ((small_iff.mp hx).1.trans hs) ((small_iff.mp hy).1.trans hs)
    ((both hx hy).trans hr),abs_mul,abs_of_nonneg (wt_pos a _)]
  have he : |∑ J ∈ (shared X Y).powerset,
      bargain a (shared X Y) J * signed ((X ∪ Y) \ J)| ≤ 262144 := by
    apply (Quint.ceiling (M := 4096) (fun J => ?_)).trans
    · have h1 := six_count ((card_le_card (inter_subset_left (s₁ := X) (s₂ := Y))).trans
        (small_iff.mp hx).2)
      rw [card_powerset] at h1
      unfold shared
      have hh : (↑(2 ^ (X ∩ Y).card : ℕ) : ℝ) ≤ 64 := by exact_mod_cast h1
      linarith
    rw [abs_mul]
    exact (mul_le_mul (bargain_bound a _ _)
      (signed_twelve ((card_le_card sdiff_subset).trans (both hx hy)))
      (abs_nonneg _) zero_le_one).trans (by norm_num)
  apply (mul_le_mul_of_nonneg_left he (wt_pos a _)).trans
  rw [wt_tail]
  unfold tail
  exact le_of_eq (by ring)

lemma diff_fibre (C : Finset V) (X D : V) :
    (C.filter fun Y => Y \ X = D).card ≤ X.powerset.card := by
  refine card_le_card_of_injOn (fun Y => Y ∩ X)
    (fun Y _ => mem_powerset.mpr inter_subset_right) ?_
  intro A hA B hB he
  dsimp at he
  have e := (mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm
  exact (sdiff_union_inter A X).symm.trans
    ((congrArg₂ (· ∪ ·) e he).trans (sdiff_union_inter B X))

lemma cap_row (a : Coin) (hr : 12 ≤ R) (hs : range N ⊆ S)
    (hx : X ∈ six N) (hc : C ⊆ six N) :
    ∑ Y ∈ C, |matrix a R S X Y| ≤
      16777216 * wt a X * weightSum a (C.image (· \ X)) := by
  have hf : ∀ Y ∈ C, Y \ X ∈ C.image (· \ X) := fun _ h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to hf,weightSum,mul_sum]
  refine sum_le_sum fun D _ => ?_
  have hd := (diff_fibre C X D).trans (six_count (small_iff.mp hx).2)
  calc
    _ ≤ ∑ _Y ∈ C with _Y \ X = D, 262144 * wt a X * wt a D := by
      refine sum_le_sum fun Y hY => ?_
      obtain ⟨hy,he⟩ := mem_filter.mp hY
      simpa only [he] using cash a hr hs hx (hc hy)
    _ ≤ 64 * (262144 * wt a X * wt a D) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by
        have := wt_pos a X; have := wt_pos a D; positivity)
    _ = _ := by ring

lemma Size.filtered (h : Size a N σ K) (hr : 12 ≤ R) (hs : range N ⊆ S)
    (hx : X ∈ six N) (hc : C ⊆ six N)
    (he : σ = τ ∧ (∀ Y ∈ C, Burn X (Y \ X)) ∨ τ = 1) :
    ∑ Y ∈ C, |matrix a R S X Y| ≤ τ * K^7 * wt a X := by
  let G := C.filter fun Y => matrix a R S X Y ≠ 0
  have hh : G ⊆ six N := (filter_subset _ _).trans hc
  have hg : (∑ Y ∈ C, |matrix a R S X Y|) = ∑ Y ∈ G, |matrix a R S X Y| := by
    exact (sum_subset (filter_subset _ _) fun i hi hu =>
      abs_eq_zero.mpr (by by_contra ht; exact hu (mem_filter.mpr ⟨hi,ht⟩))).symm
  have hx6 := (small_iff.mp hx).2
  have hb : Batch X N 6 (G.image (· \ X)) := by
    intro D hd
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hd
    have h6 := hh hy
    have hD := small_iff.mp (small_sub h6 (sdiff_subset (t := X)))
    exact ⟨hD.1,(reflected_row hr hs hx h6 (mem_filter.mp hy).2).seen.reach hD.2,hD.2⟩
  have hτ : 0 < τ := by rcases he with ⟨rfl,_⟩|rfl; exact h.pos; norm_num
  have hw : weightSum a (G.image (· \ X)) ≤ τ*K^6 := by
    rcases he with ⟨rfl,he⟩|rfl
    · refine h.scorched (by omega) hb (fun D hD => ?_)
      obtain ⟨Y,hY,rfl⟩ := mem_image.mp hD
      exact he _ (mem_filter.mp hY).1
    rw [one_mul]
    exact h.reachable (by omega) hb
  have hp := wt_pos a X
  have hk := h.kp
  rw [hg]
  apply (cap_row a hr hs hx hh).trans
  calc
    _ ≤ K * wt a X * (τ*K^6) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [h.large]) hp) hw
        (sum_nonneg fun D _ => wt_pos a D) (by positivity)
    _ = _ := by ring

theorem Size.full (h : Size a N σ K) (hr : 12 ≤ R) (hs : range N ⊆ S)
    (hx : X ∈ six N) :
    ∑ Y ∈ six N, |matrix a R S X Y| ≤ K^7 * wt a X := by
  simpa only [one_mul] using h.filtered hr hs hx (subset_refl _) (Or.inr rfl)

theorem Size.burn (h : Size a N σ K) (hr : 12 ≤ R) (hs : range N ⊆ S)
    (hx : X ∈ six N) :
    ∑ Y ∈ six N with Burn X (Y \ X), |matrix a R S X Y| ≤ σ * K^7 * wt a X :=
  h.filtered hr hs hx (filter_subset _ _)
    (Or.inl ⟨rfl,fun _ hy => (mem_filter.mp hy).2⟩)

end Erdos749.Moment.Sextet
