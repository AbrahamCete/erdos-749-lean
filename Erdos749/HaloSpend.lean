import Erdos749.HaloChange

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

/-- θ (here κ) is the localizer margin, separate from the rank-patch price. -/
structure Stocked (a : Coin) (N R : ℕ) (δ σ ρ K Ω κ : ℝ) : Prop where
  cap : Capacity a N σ ρ K Ω
  stock : Stock a 2 R δ σ
  room : 40 ≤ R
  pos : 0 < κ
  small : κ ≤ 1
  thin : ρ ≤ κ^2
  budget : 16*κ*(2*K)^24 ≤ δ^4

lemma Stocked.raw (h : Stocked a N R δ σ ρ K Ω κ)
    (hg : Gate n L q) (hn : n < L) (hm : m < L)
    (hs : range N ⊆ range L) (hu : U ∈ six N) (b : M) :
    8*κ*K^7*(2*K)^7 * norm2 a (mini N m U) b ≤
      Mosaic.E a R (range L) (q * (Sextet.raw (mini N m U) b ^ 2)) := by
  have hk := h.cap.kp
  have ht := h.pos
  have hw := norm2_nn a (mini N m U) (subtotal (mini N m U) b)
  apply le_trans _ (hg.expectation h.stock h.room hn hm hs hu b)
  apply (mul_le_mul_of_nonneg_left (restore_mini h.cap.rates hu m b) (by positivity)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hw
  linarith only [h.budget,show 0 ≤ κ*K^24 by positivity]

lemma Stocked.spend_with (h : Stocked a N R δ σ ρ K Ω κ)
    (hl : Line n (range L) G c) (hg : ∀ m < L, ∀ U ∈ six N, ∀ b,
      8*κ*K^7*(2*K)^7 * norm2 a (mini N m U) b ≤
        Mosaic.E a R (range L) (panel G c * (Sextet.raw (mini N m U) b ^ 2)))
    (hm : m < L)
    (hs : range N ⊆ range L) (hu : U ∈ six N) (b : M) :
    4*κ*K^7*norm2 a (mini N m U) (change a (mini N m U) b) ≤
      Mosaic.E a R (range L) (panel G c * poly a (mini N m U) (change a (mini N m U) b) *
        poly a (mini N m U) (change a (mini N m U) b)) := by
  let C := mini N m U
  let Z := short N \ C
  let d := change a C b
  let B := norm2 a C b
  let Q := poly a C d
  let P := poly a Z d
  let Ψ := Mosaic.E a R (range L)
  let A := panel G c
  have hc : C ⊆ short N := mini_sub _ _ _
  have hz : Z ⊆ short N := sdiff_subset
  have hk := h.cap.kp
  have ht := h.pos
  have hr : 12 ≤ R := (show 12 ≤ 40 by decide).trans h.room
  have hw : 0 ≤ B := norm2_nn a _ _
  have h1 : norm2 a C d ≤ (2*K)^7*B := by
    simpa only [one_mul] using transport_mini (m := m) h.cap.rates hu hc (Or.inr rfl) b
  have h2 : norm2 a Z d ≤ κ^2*(2*K)^7*B := by
    apply (transport_mini (m := m) h.cap.rates hu hz (Or.inl ⟨rfl,sdiff_disjoint⟩) b).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.thin (by positivity)) hw
  have h3 : norm2 a Z d ≤ (2*K)^7*B := by
    apply h2.trans
    have hu := pow_le_one₀ ht.le h.small (n := 2)
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) hu) hw
  have hp : Ψ (A * P * Q) ≤ κ*K^7*(2*K)^7*B :=
    modest ht hk (hl.modulus h.cap hr hs hz hc d d ht.le) h2 h1
  have hq : Ψ (A * P * P) ≤ κ*K^7*(2*K)^7*B :=
    modest ht hk (hl.modulus h.cap hr hs hz hz d d ht.le) h2 h3
  have he : Sextet.raw C b = Q+P := short_split a hc b
  have ha : 8*κ*K^7*(2*K)^7*B ≤ Ψ (A * (Sextet.raw C b ^ 2)) :=
    hg m hm U hu b
  rw [he,sq,← mul_assoc,mul_add A,add_mul,mul_add,mul_add,mul_right_comm A Q P,
    map_add,map_add,map_add] at ha
  change 4*κ*K^7*norm2 a C d ≤ Ψ (A * Q * Q)
  apply (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
  linarith only [hp,hq,ha,show 0 ≤ κ*K^7*(2*K)^7*B by positivity]

theorem Stocked.coercive_with (h : Stocked a N R δ σ ρ K Ω κ)
    (hl : Line n (range L) G c) (hg : ∀ m < L, ∀ U ∈ six N, ∀ b,
      8*κ*K^7*(2*K)^7 * norm2 a (mini N m U) b ≤
        Mosaic.E a R (range L) (panel G c * (Sextet.raw (mini N m U) b ^ 2)))
    (hn : n < L) (hm : 2*N+1 ≤ L) (b : M) :
    2*κ*K^7 * norm2 a (short N) b ≤
      Mosaic.E a R (range L) (panel G c * poly a (short N) b * poly a (short N) b) := by
  have hs : range N ⊆ range L := range_mono (by omega)
  apply hl.assemble h.cap ((by decide : 12 ≤ 40).trans h.room) hs h.pos h.thin
  intro m hm' U hu d
  obtain ⟨b,hb⟩ := onto a (mini N m U) d
  obtain ⟨he,hg'⟩ := Sextet.restrict a hb
  simpa only [he,hg'] using h.spend_with hl hg (show m < L by omega) hs hu b

lemma Stocked.spend (h : Stocked a N R δ σ ρ K Ω κ)
    (hl : Line n (range L) G c) (hg : Gate n L (panel G c))
    (hn : n < L) (hm : m < L)
    (hs : range N ⊆ range L) (hu : U ∈ six N) (b : M) :
    4*κ*K^7*norm2 a (mini N m U) (change a (mini N m U) b) ≤
      Mosaic.E a R (range L) (panel G c * poly a (mini N m U) (change a (mini N m U) b) *
        poly a (mini N m U) (change a (mini N m U) b)) :=
  h.spend_with hl (fun _ hm _ hu => h.raw hg hn hm hs hu) hm hs hu b

theorem Stocked.coercive (h : Stocked a N R δ σ ρ K Ω κ)
    (hl : Line n (range L) G c) (hg : Gate n L (panel G c))
    (hn : n < L) (hm : 2*N+1 ≤ L) (b : M) :
    2*κ*K^7 * norm2 a (short N) b ≤
      Mosaic.E a R (range L) (panel G c * poly a (short N) b * poly a (short N) b) :=
  h.coercive_with hl (fun _ hm' _ hu => h.raw hg hn hm' (range_mono (by omega)) hu) hn hm b

end Erdos749.Moment.Halo
