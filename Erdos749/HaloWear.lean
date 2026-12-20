import Erdos749.HaloSplice
import Erdos749.HaloSpend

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

/-- A single inclusion kernel at every scale. -/
structure Uniform (a : Coin) (R : ℕ) (δ σ ρ τ : ℝ) : Prop where
  reserves : ∀ L, Crown.Reserve a L R δ σ ρ Zenith.base ((2*L+1:ℕ)+1:ℝ) τ
  stock : Stock a 2 R δ σ
  room : 40 ≤ R
  margin : 16*τ*(2*Zenith.base)^24 ≤ δ^4

lemma Uniform.stocked (h : Uniform a R δ σ ρ τ) (N) :
    Stocked a N R δ σ ρ Zenith.base ((2*N+1:ℕ)+1:ℝ) τ := by
  have hh := (h.reserves N).frame
  exact ⟨hh.cap,h.stock,h.room,hh.pos,hh.small,hh.thin,h.margin⟩

lemma Uniform.payment (h : Uniform a R δ σ ρ τ) (hl : Line n (range L) G c)
    (hs : range N ⊆ range L) (b : M)
    (hh : 2*τ*Zenith.base^7 * norm2 a (short N) b ≤
      Mosaic.E a R (range L) (panel G c * poly a (short N) b * poly a (short N) b)) :
    τ * norm2 a (short N) b ≤
      Crown.law a R τ (range L) (panel G c * poly a (short N) b * poly a (short N) b) := by
  have he := h.reserves L
  have ht := he.frame.pos
  have hr := he.extra.rp
  have hk := he.extra.kp
  have hx := norm2_nn a (short N) b
  have h1 := mul_le_mul_of_nonneg_right he.small hx
  have h2 := mul_le_mul_of_nonneg_left hh ht.le
  have h3 := hl.patch_bound he.extra hs b
  have h4 := mul_le_mul_of_nonneg_right (one_le_pow₀ (show 1 ≤ Zenith.base by
    linarith [base_large]) (n:=7)) (show 0 ≤ τ^2*norm2 a (short N) b by positivity)
  rw [Crown.law_eval]
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add,mul_inv_cancel_left₀ ht.ne']
  linarith only [h1,h2,(abs_le.mp h3).1,h4,show 0 ≤ ρ*Zenith.base^12*norm2 a (short N) b
    by positivity]

theorem Uniform.panel_ok (h : Uniform a R δ σ ρ τ)
    (hl : Line n (range L) G c) (hg : Gate n L (panel G c))
    (hn : n < L) (hm : 2*N+1 ≤ L) (b : M) :
    τ * norm2 a (short N) b ≤
      Crown.law a R τ (range L) (panel G c * poly a (short N) b * poly a (short N) b) :=
  h.payment hl (range_mono (by omega)) b ((h.stocked N).coercive hl hg hn hm b)

lemma poly_inter (a : Coin) (N) (b : M) (F : V) :
    poly a (short N) b (range N ∩ F) = poly a (short N) b F := by
  simp only [Sextet.poly,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,wick]
  refine sum_congr rfl fun X hx => ?_
  congr 1
  refine prod_congr rfl fun i hi => ?_
  simp [bit,(short_iff.mp hx).1 hi]

theorem Uniform.global (h : Uniform a R δ σ ρ τ)
    (hp : Exposure.Polynomial 5 N d)
    (hg : ∀ L, 2*N+1 ≤ L → n < L → ∃ G c, Line n (range L) G c ∧
      Gate n L (panel G c) ∧ ∀ F, panel G c F = q (range N ∩ F)) :
    0 ≤ Crown.law a R τ (range N) (d^2 * q) := by
  obtain ⟨b,hb⟩ := short_basis a hp
  let L := 2*N+1+n
  have hm : 2*N+1 ≤ L := by omega
  have hn : n < L := by omega
  obtain ⟨G,c,hl,hq,he⟩ := hg L hm hn
  have hh := h.panel_ok hl hq hn hm b
  rw [← Crown.projective a (range_mono (by omega : N ≤ L))]
  have hf : (fun F => (d^2 * q) (range N ∩ F)) =
      panel G c * poly a (short N) b * poly a (short N) b := by
    funext F
    simp only [Pi.mul_apply,Pi.pow_apply,he,hb _ inter_subset_left,poly_inter]
    ring
  rw [hf]
  exact (mul_nonneg (h.reserves N).frame.pos.le (norm2_nn a _ _)).trans hh

end Erdos749.Moment.Halo
