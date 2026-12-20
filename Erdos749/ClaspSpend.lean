import Erdos749.ClaspReserve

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

lemma Stage.spend (h : Stage a N R L n e δ σ ρ K Ω τ)
    (hm : m < L) (hu : U ∈ six N) (b : M) :
    4*τ*wt a e*K^7*norm2 a (clan N m e U) (change a (clan N m e U) b) ≤
      Mosaic.E a R (range L) (Marked.test e *
        poly a (clan N m e U) (change a (clan N m e U) b) *
        poly a (clan N m e U) (change a (clan N m e U) b)) := by
  let C := clan N m e U
  let Z := free N e \ C
  let d := change a C b
  let B := norm2 a C b
  let Q := poly a C d
  let P := poly a Z d
  let Ψ := Mosaic.E a R (range L)
  let A := Marked.test e
  have hc : C ⊆ free N e := clan_sub _ _ _ _
  have hz : Z ⊆ free N e := sdiff_subset
  have hd : C ⊆ mini N m U := clan_mini _ _ _ _
  have hs : Disjoint Z (mini N m U) := disjoint_left.mpr fun _ hx hy =>
    (mem_sdiff.mp hx).2 (clan_iff.mpr ⟨hz hx,(mini_iff.mp hy).2⟩)
  have hk := h.funds.cap.kp
  have ht := h.funds.pos;have hp' := wt_pos a e
  have hw : 0 ≤ B := norm2_nn a _ _
  have h1 : norm2 a C d ≤ (2*K)^7*B := by
    simpa only [one_mul] using transport_part h.funds.cap.rates hu hd
      (hc.trans (free_sub _ _)) (Or.inr rfl) b
  have h2 : norm2 a Z d ≤ τ^2*(2*K)^7*B := by
    apply (transport_part h.funds.cap.rates hu hd (hz.trans (free_sub _ _))
      (Or.inl ⟨rfl,hs⟩) b).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.funds.thin (by positivity)) hw
  have h3 : norm2 a Z d ≤ (2*K)^7*B := by
    apply h2.trans
    have hu := pow_le_one₀ ht.le h.funds.small (n := 2)
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) hu) hw
  have hp : Ψ (A * P * Q) ≤ τ*wt a e*K^7*(2*K)^7*B :=
    modest ht hk (h.modulus hz hc d d) h2 h1
  have hq : Ψ (A * P * P) ≤ τ*wt a e*K^7*(2*K)^7*B :=
    modest ht hk (h.modulus hz hz d d) h2 h3
  have he : Sextet.raw C b = Q+P := transition a hc b
  have ha : 8*τ*wt a e*K^7*(2*K)^7*B ≤ Ψ (A * (Sextet.raw C b ^ 2)) := h.raw hm hu b
  rw [he,sq,← mul_assoc,mul_add A,add_mul,mul_add,mul_add,mul_right_comm A Q P,
    map_add,map_add,map_add] at ha
  change 4*τ*wt a e*K^7*norm2 a C d ≤ Ψ (A * Q * Q)
  apply (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
  linarith only [hp,hq,ha,show 0 ≤ τ*wt a e*K^7*(2*K)^7*B by positivity]

lemma Stage.clan_bound (h : Stage a N R L n e δ σ ρ K Ω τ)
    (hm : m < L) (hu : U ∈ six N) (d : M) :
    4*τ*wt a e*K^7*norm2 a (clan N m e U) d ≤
      Mosaic.E a R (range L) (Marked.test e *
        poly a (clan N m e U) d * poly a (clan N m e U) d) := by
  obtain ⟨b,hb⟩ := onto a (clan N m e U) d
  obtain ⟨he,hg⟩ := Sextet.restrict a hb
  simpa only [he,hg] using h.spend hm hu b

theorem Stage.coercive (h : Stage a N R L n e δ σ ρ K Ω τ) (b : M) :
    2*τ*wt a e*K^7 * norm2 a (free N e) b ≤
      Mosaic.E a R (range L) (Marked.test e * poly a (free N e) b * poly a (free N e) b) := by
  have hg (u) (hu : u ∈ (free N e).image (tag N e)) :
      4*τ*wt a e*K^7 * norm2 a (kin N e u) b ≤
        Mosaic.E a R (range L) (Marked.test e * poly a (kin N e u) b * poly a (kin N e u) b) := by
    obtain ⟨hn,hU⟩ := assigned hu
    obtain ⟨h1,h2⟩ := mask_eq (kin_clan N e u) a b
    simpa only [h1,h2] using h.clan_bound (hn.trans_le h.extent) hU (mask (kin N e u) b)
  have hh := (sum_le_sum hg).trans (h.compare b)
  rw [← Finset.mul_sum] at hh
  have hj : ∑ u ∈ (free N e).image (tag N e), norm2 a (kin N e u) b = norm2 a (free N e) b :=
    sum_fiberwise_of_maps_to (fun _ hx => mem_image_of_mem (tag N e) hx) _
  rw [hj] at hh
  linarith

end Erdos749.Moment.Clasp
