import Erdos749.CrownFace

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Crown

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


structure Frame (a : Coin) (N R : ℕ) (δ σ ρ K Ω τ : ℝ) : Prop where
  cap : Capacity a N σ ρ K Ω
  stock : Stock a 1 R δ σ
  room : 22 ≤ R
  pos : 0 < τ
  small : τ ≤ 1
  thin : ρ ≤ τ^2
  budget : 16*τ*(2*K)^24 ≤ δ^2

lemma Frame.block_cost (h : Frame a N R δ σ ρ K Ω τ) (hn : n < L)
    (hs : range N ⊆ range L) (hu : U ∈ six N) (c : M) :
    2*τ*(2*K)^7*norm2 a (block N n U) c ≤
      Mosaic.E a R (range L) (poly a (block N n U) c ^ 2) := by
  obtain ⟨b,hb⟩ := onto a (block N n U) c
  obtain ⟨he,hg⟩ := restrict a hb
  have hh := h.cap.rates.spend h.stock h.room h.pos h.small h.thin h.budget hn hs hu b
  rw [← he,← hg]
  apply hh
  intro C G hC hG
  obtain ⟨hp,hq⟩ := prune a C n U b
  obtain ⟨hr,ht⟩ := prune a G n U b
  dsimp only
  rw [hp,hq,hr,ht]
  exact face_modulus h.cap (by have := h.room; omega) hs hu
    ((filter_subset _ _).trans hC) ((filter_subset _ _).trans hG)
    (fun _ hx => (mem_filter.mp hx).2) (fun _ hx => (mem_filter.mp hx).2) _ _ h.pos.le

/-- After stripping both orientations of the two-to-six hook from the
centred matrix, its coercivity no longer depends on the second mass. -/
theorem Frame.coercive (h : Frame a N R δ σ ρ K Ω τ) (b : M) :
    4*τ*norm2 a (six N) b ≤ wideNorm a N R (range (2*N+1)) b := by
  have hs : range N ⊆ range (2*N+1) := range_mono (by omega)
  have hg (u) (hu : u ∈ (six N).image label) :
      2*τ*(2*K)^7 * norm2 a (group N u) b ≤
        Mosaic.E a R (range (2*N+1)) (poly a (group N u) b ^ 2) := by
    obtain ⟨hn,hU⟩ := assigned hu
    obtain ⟨h1,h2⟩ := mask_eq (within N u) a b
    simpa only [h1,h2] using h.block_cost hn hs hU (mask (group N u) b)
  have hh := (sum_le_sum hg).trans
    (comparison h.cap (by have := h.room; omega) hs h.pos h.thin b)
  rw [← Finset.mul_sum] at hh
  have hj : ∑ u ∈ (six N).image label, norm2 a (group N u) b = norm2 a (six N) b :=
    sum_fiberwise_of_maps_to (fun _ hx => mem_image_of_mem label hx) _
  rw [hj] at hh
  have hp := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith [h.cap.large] : 1 ≤ K) (n := 7)) h.pos.le)
    (norm2_nn a (six N) b)
  linarith only [hh,hp,mul_nonneg h.pos.le (norm2_nn a (six N) b)]

end Erdos749.Moment.Crown
