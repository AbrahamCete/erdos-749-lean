import Erdos749.MosaicPositive

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Mosaic

/-! A tile of period M²L gives the small mean slack bound
as soon as N is a constant multiple of M², with L and δ fixed. -/

open Prism
variable {a : Coin} {δ σ η r b : ℝ} {M L N : ℕ}

lemma tile_cost {t : Tile b (δ^2)} (hδ : 0 < δ)
    (ht : Pattern (2-64*δ) r t a) (hL : t.L = M^2*L) (hU : M^2 ≤ t.U) :
    3*(2*(2-64*δ)/t.U)*t.S.card^2 ≤ 12*(M:ℝ)^2*L^2 := by
  have hh : (t.S.card:ℝ) ≤ (M:ℝ)^2*L := by
    exact_mod_cast ((card_le_card t.size).trans_eq ((card_range _).trans hL))
  have hg : (M:ℝ)^2 ≤ t.U := by exact_mod_cast hU
  have hu : 0 < (t.U:ℝ) := by exact_mod_cast t.Upos
  have hx := ht.upos
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hu]
  apply (mul_le_mul (by linarith : 3*(2*(2-64*δ)) ≤ 12)
    (pow_le_pow_left₀ (by positivity) hh 2) (by positivity) (by norm_num)).trans
  linarith only [mul_le_mul_of_nonneg_left hg
    (by positivity : 0 ≤ (M:ℝ)^2*L^2)]

lemma invoice {t : Tile b (δ^2)} (ha : Localize.Fits a δ)
    (ht : Pattern (2-64*δ) r t a) (hL : t.L = M^2*L) (hU : M^2 ≤ t.U)
    (hN : (M:ℝ)^2*L^2 ≤ δ^2*N) :
    ∑ n ∈ range N, Shield.slack a δ n ≤ 166*δ*N := by
  have h₀ := ha.pos
  have he (n) : 128*δ*Shield.slack a δ n ≤ 128*δ*(165*δ) + Prism.slope a (2-64*δ) 0 n := by
    unfold Shield.slack Prism.slope
    split <;> nlinarith [ha.total n]
  have hh := sum_le_sum (s := range N) (fun i _ => he i)
  rw [← Finset.mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hh
  have hs : ∑ i ∈ range N, a.p (i/2) ≤ N*δ^2 := by
    simpa using sum_le_card_nsmul (range N) (fun i => a.p (i/2)) (δ^2)
      (fun i _ => ha.tiny _)
  have hc := tile_cost h₀ ht hL hU
  apply le_of_mul_le_mul_left _ (show 0 < 128*δ by positivity)
  linarith only [hh,ht.invoice N 0,hs,hc,hN,
    show (0:ℝ) ≤ δ^2*N by positivity,show (0:ℝ) ≤ δ^3*N by positivity]

end Erdos749.Moment.Mosaic
