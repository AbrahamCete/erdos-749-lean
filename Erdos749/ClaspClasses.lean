import Erdos749.ClaspRows

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Clasp

open Mosaic Quint Localize Sextet Zenith Halo
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}
  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c d q : M} {τ : ℝ}
  {e f W G₀ X₀ Y₀ : V} {u v t : ℕ} {ψ : M →ₗ[ℝ] ℝ}

def kin (N : ℕ) (e : V) (x : ℕ × V) := (free N e).filter fun X => tag N e X = x
def clan (N m : ℕ) (e U : V) := (free N e).filter fun X => extra m X = U

lemma clan_iff : X ∈ clan N m e U ↔ X ∈ free N e ∧ extra m X = U := mem_filter
lemma clan_sub (N m e U) : clan N m e U ⊆ free N e := filter_subset _ _
lemma clan_mini (N m e U) : clan N m e U ⊆ mini N m U := fun _ hx =>
  mini_iff.mpr ⟨free_sub _ _ (clan_iff.mp hx).1,(clan_iff.mp hx).2⟩
lemma kin_clan (N e) (u : ℕ × V) : kin N e u ⊆ clan N u.1 e u.2 := by
  intro X hx
  obtain ⟨hm,rfl⟩ := mem_filter.mp hx
  exact clan_iff.mpr ⟨hm,rfl⟩

lemma assigned {v : ℕ × V} (hv : v ∈ (free N e).image (tag N e)) :
    v.1 < 2*N+1 ∧ v.2 ∈ six N := by
  obtain ⟨X,hx,rfl⟩ := mem_image.mp hv
  exact ⟨pivot_lt _ _,small_sub (short_sub _ (free_sub _ _ hx)) (extra_sub _ _)⟩

lemma split_sum (f : V → V → ℝ) (N e) :
    (∑ u ∈ (free N e).image (tag N e), ∑ X ∈ kin N e u, ∑ Y ∈ kin N e u, f X Y) =
      ∑ X ∈ free N e, ∑ Y ∈ free N e, if tag N e Y = tag N e X then f X Y else 0 := by
  have hh (X) (hx : X ∈ free N e) : tag N e X ∈ (free N e).image (tag N e) :=
    mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hh]
  refine sum_congr rfl fun u _ => sum_congr rfl fun X hx => ?_
  rw [(mem_filter.mp hx).2,← sum_filter]
  rfl

lemma Stage.off (h : Stage a N R L n e δ σ ρ K Ω τ)
    (hx : X ∈ free N e) (hy : Y ∈ free N e) (hne : tag N e Y ≠ tag N e X) :
    |ink a R (range L) e X Y| ≤
      fire a R (range L) n e X Y + fire a R (range L) n e Y X := by
  have h1 := (fire_bound a R (range L) n e X Y).1
  have h2 := (fire_bound a R (range L) n e Y X).1
  by_cases hz : ink a R (range L) e X Y = 0
  · rw [hz,abs_zero];exact add_nonneg h1 h2
  by_cases hb : Burn (stem n X e) (Y \ (X ∪ e))
  · exact le_add_of_le_of_nonneg (le_of_eq (ite_eq_left hb).symm) h2
  by_cases hg : Burn (stem n Y e) (X \ (Y ∪ e))
  · rw [ink_sym]
    exact le_add_of_nonneg_of_le h1 (le_of_eq (ite_eq_left hg).symm)
  obtain ⟨hX,dx⟩ := free_iff.mp hx;obtain ⟨hY,dy⟩ := free_iff.mp hy
  obtain ⟨hX',hxc⟩ := short_iff.mp hX;obtain ⟨hY',hyc⟩ := short_iff.mp hY
  have hq : Paired n X Y e :=
    ⟨⟨hxc,hyc,h.chip,hb,ink_links h.room h.sub h.chip (h.inside.trans h.sub) hX hY hz⟩,
      ⟨hyc,hxc,h.chip,hg,ink_links h.room h.sub h.chip (h.inside.trans h.sub) hY hX
        (by rwa [ink_sym])⟩⟩
  exact False.elim (hne (same hq.swap (union_subset hY' h.inside)
    (union_subset hX' h.inside) dy dx))

lemma Stage.compare (h : Stage a N R L n e δ σ ρ K Ω τ) (b : M) :
    (∑ u ∈ (free N e).image (tag N e),
      Mosaic.E a R (range L) (Marked.test e * poly a (kin N e u) b * poly a (kin N e u) b)) ≤
      Mosaic.E a R (range L) (Marked.test e * poly a (free N e) b * poly a (free N e) b) +
        2*τ*wt a e*K^7*norm2 a (free N e) b := by
  simp_rw [Halo.gram]
  let f := fun X Y => b X*b Y*form a (Mosaic.E a R (range L)) (Marked.test e) X Y
  rw [split_sum f]
  let g := fire a R (range L) n e
  have hh (X) (hx : X ∈ free N e) (Y) (hy : Y ∈ free N e) :
      (if tag N e Y = tag N e X then f X Y else 0) ≤ f X Y +
        (|b X*b Y| * g X Y + |b Y*b X| * g Y X) := by
    split
    · exact le_add_of_nonneg_right (add_nonneg
        (mul_nonneg (abs_nonneg _) (fire_bound _ _ _ _ _ _ _).1)
        (mul_nonneg (abs_nonneg _) (fire_bound _ _ _ _ _ _ _).1))
    next hne =>
      rw [mul_comm (b Y) (b X),← mul_add]
      have hp := neg_le_abs (f X Y)
      have hd : |f X Y| ≤ |b X*b Y| * (g X Y + g Y X) := by
        unfold f
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (h.off hx hy hne) (abs_nonneg _)
      linarith only [hp,hd]
  apply le_trans (sum_le_sum fun X hx => sum_le_sum fun Y hy => hh X hx Y hy)
  simp only [sum_add_distrib]
  apply add_le_add_right
  conv_lhs => rhs; rw [sum_comm]
  unfold g
  linarith [h.paid b]

end Erdos749.Moment.Clasp
