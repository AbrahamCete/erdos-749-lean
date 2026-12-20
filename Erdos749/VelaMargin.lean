import Erdos749.VelaSchur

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

lemma lower_raw (h : Band (a.total n) β) (st : Stocked a N R δ σ ρ K Ω τ)
    (hb : 16*τ*(2*K)^24 ≤ β*δ^4) (hs : range N ⊆ range L)
    (hn : n < L) (hm : m < L) (hu : U ∈ six N) (b : M) :
    8*τ*K^7*(2*K)^7 * norm2 a (mini N m U) b ≤
      Mosaic.E a R (range L) (tilt n (2*β) * (Sextet.raw (mini N m U) b ^ 2)) := by
  let C := mini N m U
  have ht := st.pos
  have hk := st.cap.kp
  have hp := norm2_nn a C b
  have hk1 := show 1 ≤ K by linarith only [st.cap.large]
  have hl := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hk1 (show 16 ≤ 24 by decide)) (mul_nonneg ht.le hp)
  have he : tilt n (2*β) = tilt n β + β • (1:M) := by
    funext F
    simp only [tilt,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he,add_mul,map_add,smul_mul_assoc,one_mul,map_smul,smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (raw_error h st hs hn hm hu b)
    (show 0 ≤ (2*K)^10 by positivity)
  have h2 := mul_le_mul_of_nonneg_left (basic st hm hs hu b) h.pos.le
  have h3 := mul_le_mul_of_nonneg_right hb hp
  have h4 : 0 ≤ τ*K^16*norm2 a C b := by positivity
  apply le_of_mul_le_mul_left _ (show 0 < (2*K)^10 by positivity)
  unfold C at *
  linarith only [hl,h1,h2,h3,h4]

def asks (β : ℝ) : M := fun e => if e = ∅ then 2*β-1 else 1

lemma offer (h : Band (a.total n) β) (hl : n < L) :
    Line n (range L) (insert ∅ (pairsAt n)) (asks β) ∧
    panel (insert ∅ (pairsAt n)) (asks β) = tilt n (2*β) := by
  have hn (e) (he : e ∈ pairsAt n) : e ≠ ∅ := (strict_chip he).2.1.ne_empty
  constructor
  · constructor
    · intro e he
      rcases mem_insert.mp he with rfl|hg
      · exact fun _ hi => False.elim (notMem_empty _ hi)
      exact (strict_chip hg).1
    · intro e he
      rcases mem_insert.mp he with rfl|hg
      · exact empty_subset _
      exact (strict_chip hg).2.2.trans (range_mono hl)
    · intro e _; rw [asks];split
      · exact abs_le.mpr (by constructor <;> linarith only [h.pos,h.le])
      norm_num
  have h0 : (∅ : V) ∉ pairsAt n := fun h => hn _ h rfl
  rw [panel,sum_insert h0,tilt,← score_strict,score,add_comm]
  congr 1
  exact sum_congr rfl fun e he => by simp [asks,hn e he]

lemma lower_bound (h : Band (a.total n) β) (st : Uniform a R δ σ ρ τ)
    (hb : 16*τ*(2*Zenith.base)^24 ≤ β*δ^4) (hn : n < L) (hl : 2*N+1 ≤ L) (b : M) :
    τ * norm2 a (short N) b ≤
      Crown.law a R τ (range L) (tilt n (2*β) * poly a (short N) b * poly a (short N) b) := by
  obtain ⟨hg,he⟩ := offer h hn
  rw [← he]
  have hs : range N ⊆ range L := range_mono (by omega)
  apply st.payment hg hs
  apply (st.stocked N).coercive_with hg _ hn hl
  intro m hm U hu c
  rw [he]
  exact lower_raw h (st.stocked N) hb hs hn hm hu c

theorem band_cover (h : Band (a.total n) β) (st : Uniform a R δ σ ρ τ)
    (hb : 16*τ*(2*Zenith.base)^24 ≤ β*δ^4) (hn : n < N)
    (hp : Exposure.Polynomial 5 N d) :
    0 ≤ Crown.law a R τ (range N) (d^2 * tilt n (2*β)) := by
  obtain ⟨b,hb'⟩ := short_basis a hp
  rw [← Crown.projective a (range_mono (by omega : N ≤ 2*N+1))]
  have hh (F) : hits n (range N ∩ F) = hits n F := by
    ext i; simp only [hits,mem_filter,mem_inter,mem_range,slot]
    by_cases h : i < n-i
    · simp [show i < N by omega,show n-i < N by omega]
    simp [h]
  have hq : (fun F => (d^2 * tilt n (2*β)) (range N ∩ F)) =
      tilt n (2*β) * poly a (short N) b * poly a (short N) b := by
    funext F
    simp only [Pi.mul_apply,Pi.pow_apply,hb' _ inter_subset_left,poly_inter,
      tilt,strict,count,hh,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply]
    ring
  rw [hq]
  exact (mul_nonneg (st.reserves N).frame.pos.le (norm2_nn a _ _)).trans
    (lower_bound h st hb (by omega) le_rfl b)

end Erdos749.Moment.Vela
