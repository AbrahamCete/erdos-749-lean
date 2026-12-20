import Erdos749.VelaError

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Vela

open Mosaic Quint Localize Sextet Zenith Halo
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}
  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c d q : M} {τ : ℝ}
  {e f W G₀ X₀ Y₀ : V} {u v t : ℕ} {ψ : M →ₗ[ℝ] ℝ}

  {μ β : ℝ}
  {w : Draw}

lemma priced (h : Capacity a N σ ρ K Ω) (n) (hx : X ∈ mini N m U) (hg : G ⊆ mini N m U)
    (hh : κ = ρ ∧ (∀ Y ∈ G, spent m n X Y) ∨ κ = 1) :
    ∑ Y ∈ G, wt a (X ∪ Y) ≤ 32*κ*K^6*wt a X := by
  let P := cards m n X
  have hm := cards_m m n X
  have hc := (short_iff.mp (mini_sub _ _ _ hx)).2
  have hp : P.card ≤ 14 := by
    have := keys_size n X; have := keys_size m (keys n X)
    unfold P cards
    omega
  have hf : Series a P N 6 (G.image (· \ X)) := by
    intro D hd
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hd
    have hu := mini_iff.mp (hg hy)
    refine ⟨?_,(card_le_card sdiff_subset).trans ((short_iff.mp hu.1).2.trans (by decide))⟩
    intro Q B hq hb he i hi
    obtain ⟨j,hj,hje,hij⟩ := complement (mini_iff.mp hx).2 hu.2 (hb hi)
    have h1 := values_mono hq hm
    by_cases hj' : j ∈ Q
    · exact Or.inl (mate h1 hj' hij)
    exact Or.inr (Or.inl ⟨j,(mem_union.mp (he hj)).resolve_left hj',hje,hij ▸ h1⟩)
  have he : weightSum a (G.image (· \ X)) ≤ κ*K^6 := by
    rcases hh with ⟨rfl,hh⟩|rfl
    · apply h.burn hp hf
      intro D hd
      obtain ⟨Y,hy,rfl⟩ := mem_image.mp hd
      exact hh Y hy
    rw [one_mul]
    exact h.series (by omega) hf
  have hm := mul_le_mul_of_nonneg_right he (mul_nonneg (by norm_num : (0:ℝ) ≤ 32) (wt_pos a X))
  apply le_trans _ (hm.trans_eq (by ring))
  have hs : ∀ Y ∈ G, Y \ X ∈ G.image (· \ X) := fun _ h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to hs,weightSum,Finset.sum_mul]
  refine sum_le_sum fun D _ => ?_
  have hD : (G.filter (fun Y => Y \ X = D)).card ≤ 32 :=
    (diff_fibre _ _ _).trans (by rw [card_powerset]; exact Nat.pow_le_pow_right (by decide) hc)
  calc
    _ = ∑ Y ∈ G with Y \ X = D, wt a D * wt a X := by
      refine sum_congr rfl fun Y hy => ?_
      rw [← (mem_filter.mp hy).2]
      have hh := prod_sdiff (f:=a.p) (subset_union_left : X ⊆ X ∪ Y)
      rw [show (X ∪ Y) \ X = Y \ X by ext; simp;tauto] at hh
      exact hh.symm
    _ ≤ 32 * (wt a D * wt a X) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD) (mul_nonneg (wt_pos a D) (wt_pos a X))
    _ = _ := by ring

lemma full_row (h : Capacity a N σ ρ K Ω) (hx : X ∈ mini N m U) :
    ∑ Y ∈ mini N m U, wt a (X ∪ Y) ≤ 32*K^6*wt a X := by
  simpa only [mul_one] using priced h 0 hx (subset_refl _) (κ:=1) (Or.inr rfl)

lemma bad_row (h : Capacity a N σ ρ K Ω) (n) (hx : X ∈ mini N m U) :
    ∑ Y ∈ mini N m U, debt a m n X Y ≤ 32*ρ*K^6*wt a X := by
  rw [show debt a m n X = fun Y => if spent m n X Y then wt a (X ∪ Y) else 0 from rfl,← sum_filter]
  exact priced h n hx (filter_subset _ _) (Or.inl ⟨rfl,fun _ hy => (mem_filter.mp hy).2⟩)

lemma bad_column (h : Capacity a N σ ρ K Ω) (n) (hy : Y ∈ mini N m U) :
    ∑ X ∈ mini N m U, debt a m n X Y ≤ 32*K^6*wt a Y := by
  apply le_trans _ (full_row h hy)
  refine sum_le_sum fun X _ => ?_
  unfold debt
  rw [union_comm X Y]
  split <;> first | exact le_rfl | exact wt_pos _ _

end Erdos749.Moment.Vela
