import Erdos749.HaloSchur

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Halo

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}
  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c d q : M} {τ : ℝ}
  {e f W G₀ X₀ Y₀ : V} {u v t : ℕ} {ψ : M →ₗ[ℝ] ℝ}

def club (N n : ℕ) (u : ℕ × V) := (short N).filter fun X => route n X = u
def mini (N m : ℕ) (U : V) := (short N).filter fun X => extra m X = U

lemma mini_iff : X ∈ mini N m U ↔ X ∈ short N ∧ extra m X = U := mem_filter
lemma mini_sub (N m U) : mini N m U ⊆ short N := filter_subset _ _
lemma mini_block (N m U) : mini N m U ⊆ block N m U := fun _ hx =>
  block_iff.mpr ⟨short_sub N (mini_iff.mp hx).1,(mini_iff.mp hx).2⟩
lemma club_mini (N n : ℕ) (u : ℕ × V) : club N n u ⊆ mini N u.1 u.2 := by
  intro X hx
  obtain ⟨hm,rfl⟩ := mem_filter.mp hx
  exact mini_iff.mpr ⟨hm,rfl⟩

lemma assigned_to {v : ℕ × V} (hv : v ∈ (short N).image (route n)) :
    (v.1 = n ∨ v.1 < 2*N+1) ∧ v.2 ∈ six N := by
  obtain ⟨X,hx,rfl⟩ := mem_image.mp hv
  refine ⟨?_,small_sub (short_sub _ hx) (extra_sub _ _)⟩
  change target n X = n ∨ target n X < _
  unfold target
  split
  · exact Or.inl rfl
  · exact Or.inr (labels_small (short_iff.mp hx).1)

lemma split_sum (f : V → V → ℝ) (N n : ℕ) :
    (∑ u ∈ (short N).image (route n), ∑ X ∈ club N n u, ∑ Y ∈ club N n u, f X Y) =
      ∑ X ∈ short N, ∑ Y ∈ short N, if route n Y = route n X then f X Y else 0 := by
  have hh (X) (hx : X ∈ short N) : route n X ∈ (short N).image (route n) :=
    mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hh]
  refine sum_congr rfl fun u _ => sum_congr rfl fun X hx => ?_
  rw [(mem_filter.mp hx).2,← sum_filter]
  rfl

lemma Line.compare (hl : Line n S G c) (h : Capacity a N σ ρ K Ω) (hr : 12 ≤ R)
    (hs : range N ⊆ S) (ht : 0 < τ) (hρ : ρ ≤ τ^2) (b : M) :
    (∑ u ∈ (short N).image (route n),
      Mosaic.E a R S (panel G c * poly a (club N n u) b * poly a (club N n u) b)) ≤
      Mosaic.E a R S (panel G c * poly a (short N) b * poly a (short N) b) +
        2*τ*K^7*norm2 a (short N) b := by
  simp_rw [gram]
  let f := fun X Y => b X*b Y*form a (Mosaic.E a R S) (panel G c) X Y
  rw [split_sum f]
  have hh (X) (hx : X ∈ short N) (Y) (hy : Y ∈ short N) :
      (if route n Y = route n X then f X Y else 0) ≤ f X Y +
        (|b X*b Y| * fees a R S G n X Y + |b Y*b X| * fees a R S G n Y X) := by
    split
    · exact le_add_of_nonneg_right (add_nonneg
        (mul_nonneg (abs_nonneg _) (fee_pos _ _ _ _ _ _ _))
        (mul_nonneg (abs_nonneg _) (fee_pos _ _ _ _ _ _ _)))
    next hne =>
      rw [mul_comm (b Y) (b X),← mul_add]
      have hp := neg_le_abs (f X Y)
      have hd : |f X Y| ≤ |b X*b Y| * (fees a R S G n X Y + fees a R S G n Y X) := by
        unfold f
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hl.off a hr hs hx hy hne) (abs_nonneg _)
      linarith only [hp,hd]
  apply le_trans (sum_le_sum fun X hx => sum_le_sum fun Y hy => hh X hx Y hy)
  simp only [sum_add_distrib]
  apply add_le_add_right
  conv_lhs => rhs; rw [sum_comm]
  linarith [hl.priced h hr hs ht hρ b]

/-- Passing from genuine two-target blocks back to global localizers costs
two copies of the directed Schur estimate. -/
theorem Line.assemble (hl : Line n S G c) (h : Capacity a N σ ρ K Ω) (hr : 12 ≤ R)
    (hs : range N ⊆ S) (ht : 0 < τ) (hρ : ρ ≤ τ^2)
    (hc : ∀ m, (m = n ∨ m < 2*N+1) → ∀ U ∈ six N, ∀ b : M,
      4*τ*K^7 * norm2 a (mini N m U) b ≤
        Mosaic.E a R S (panel G c * poly a (mini N m U) b * poly a (mini N m U) b))
    (b : M) :
    2*τ*K^7 * norm2 a (short N) b ≤
      Mosaic.E a R S (panel G c * poly a (short N) b * poly a (short N) b) := by
  have hg (u) (hu : u ∈ (short N).image (route n)) :
      4*τ*K^7 * norm2 a (club N n u) b ≤
        Mosaic.E a R S (panel G c * poly a (club N n u) b * poly a (club N n u) b) := by
    obtain ⟨hn,hU⟩ := assigned_to hu
    obtain ⟨h1,h2⟩ := mask_eq (club_mini N n u) a b
    simpa only [h1,h2] using hc _ hn _ hU (mask (club N n u) b)
  have hh := (sum_le_sum hg).trans (hl.compare h hr hs ht hρ b)
  rw [← Finset.mul_sum] at hh
  have hj : ∑ u ∈ (short N).image (route n), norm2 a (club N n u) b = norm2 a (short N) b :=
    sum_fiberwise_of_maps_to (fun _ hx => mem_image_of_mem (route n) hx) _
  rw [hj] at hh
  linarith

end Erdos749.Moment.Halo
