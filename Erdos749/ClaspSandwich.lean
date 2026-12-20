import Erdos749.ClaspTest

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


lemma budget (h : Uniform a R δ σ ρ τ) (hc : Chip n e) (he : e ⊆ range N)
    (hl : 2*N+1 ≤ L) (b : M) :
    τ*Crown.law a R τ (range L) (Marked.test e * poly a (free N e) b * poly a (free N e) b) ≤
      2*Zenith.base^7*wt a e*norm2 a (free N e) b := by
  have hs : Stage a N R L n e δ σ ρ Zenith.base ((2*N+1:ℕ)+1:ℝ) τ :=
    ⟨h.stocked N,hl,hc,he⟩
  have hb := h.reserves L
  have ht := hb.frame.pos
  have hk := hb.extra.kp
  have hh := hs.modulus (by exact Subset.rfl) (by exact Subset.rfl) b b
  have hq := patch hb.extra hs.sub hc he b
  have hn := wt_pos a e; have hm := norm2_nn a (free N e) b
  have h1 := mul_le_mul_of_nonneg_right hb.small (mul_nonneg hn hm)
  have h2 := pow_le_one₀ ht.le hb.frame.small (n:=2)
  have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ wt a e*Zenith.base^7*norm2 a (free N e) b
    by positivity)
  have h4 := mul_le_mul_of_nonneg_right
    (one_le_pow₀ (show 1 ≤ Zenith.base by linarith [base_large]) (n:=7)) (mul_nonneg hn hm)
  have h5 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hn hm)
  rw [Crown.law_eval,mul_add,mul_inv_cancel_left₀ ht.ne']
  have hz := le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)) hh
  linarith only [hz,(abs_le.mp hq).2,h1,h3,h4,h5,show 0 ≤ ρ*Zenith.base^12*wt a e*norm2 a
    (free N e) b from mul_nonneg (mul_nonneg (mul_nonneg hb.extra.rp.le (by positivity)) hn) hm]

lemma flank (h : Uniform a R δ σ ρ τ) (he : e ⊆ f) (hf : f ⊆ range N) (hc : f.card ≤ 2)
    (hl : 2*N+1 ≤ L) (b : M) :
    τ*wt a e*norm2 a (free N f) b ≤
      Crown.law a R τ (range L) (Marked.test e * poly a (free N f) b * poly a (free N f) b) := by
  obtain ⟨n,hn⟩ := chipset ((card_le_card he).trans hc)
  obtain ⟨c,hc1,hc2⟩ := forget he N a b
  rw [hc1,hc2]
  exact repaired h hn (he.trans hf) hl c

lemma charge (h : Uniform a R δ σ ρ τ) (hi : i ∉ e) (he : insert i e ⊆ f) (hf : f ⊆ range N)
    (hc : f.card ≤ 2) (hl : 2*N+1 ≤ L) (b : M) :
    Crown.law a R τ (range L) (Marked.test (insert i e) *
      poly a (free N f) b * poly a (free N f) b) ≤
      τ/4*wt a e*norm2 a (free N f) b := by
  obtain ⟨n,hn⟩ := chipset ((card_le_card he).trans hc)
  obtain ⟨c,hc1,hc2⟩ := forget he N a b
  rw [hc1,hc2]
  have hb := h.reserves L
  apply le_of_mul_le_mul_left _ hb.frame.pos
  apply (budget h hn (he.trans hf) hl c).trans
  rw [show wt a (insert i e) = a.p i * wt a e from prod_insert hi]
  have hk := hb.extra.kp
  have hh : 8*Zenith.base^7*a.p i ≤ τ^2 := by
    have hu := (hb.extra.point i).trans hb.extra.tiny
    apply le_trans _ hb.small
    have h1 := mul_le_mul_of_nonneg_left hu (show 0 ≤ 8*Zenith.base^7 by positivity)
    have h2 := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (show 1 ≤ Zenith.base by linarith [base_large]) (show 7 ≤ 12 by decide))
      hb.extra.rp.le
    linarith only [h1,h2,show 0 ≤ Zenith.base^12*ρ from mul_nonneg (by positivity) hb.extra.rp.le]
  linarith only [mul_le_mul_of_nonneg_right hh
    (mul_nonneg (wt_pos a e) (norm2_nn a (free N (insert i e)) c))]

end Erdos749.Moment.Clasp
