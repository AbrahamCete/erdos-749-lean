import Erdos749.PrismProfile

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Prism

open Exposure

variable {a ε r u Z δ : ℝ} {b : Coin} {k g : ℕ}

namespace Pattern
variable {s : Tile a ε} (h : Pattern u r s b)

include h

lemma amount_floor (N : ℕ) :
    2*u*(1-ε)*N-3*(2*u/s.U)*s.S.card^2 ≤
      (2*u/s.U) * ∑ n ∈ range N, ((tracks s.L s.S n).card:ℝ) := by
  have hL : 0 < (s.L:ℝ) := by exact_mod_cast s.Lpos
  have hU : 0 < (s.U:ℝ) := by exact_mod_cast s.Upos
  have hu := h.upos
  refine le_trans ?_
    (mul_le_mul_of_nonneg_left (floor_real s.Lpos s.size N) (by positivity))
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left s.mass.le (show 0 ≤ 2*u by positivity)) (Nat.cast_nonneg (α := ℝ) N)
  refine (sub_le_sub hh le_rfl).trans_eq ?_
  simp only [div_eq_mul_inv,mul_inv]
  ring

lemma invoice (N : ℕ) (Z : ℝ) :
    ∑ n ∈ range N, slope b u Z n ≤
      (Z+2*u*ε)*N + 3*(2*u/s.U)*s.S.card^2 + ∑ n ∈ range N, b.p (n/2) := by
  have he (n) (_ : n ∈ range N) : slope b u Z n ≤
      (Z+2*u) - (2*u/s.U)*(tracks s.L s.S n).card + b.p (n/2) := by
    unfold slope
    linarith only [h.amount n,(center_price b n).2]
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,← Finset.mul_sum]
  linarith only [h.amount_floor N]

lemma cheap (hr : 0 ≤ r) (hz : Z+2*u*ε < δ) :
    ∀ᶠ N in atTop, ∑ n ∈ range N, slope b u Z n < δ*N := by
  let c := 3*(2*u/s.U)*s.S.card^2
  have ht := ((tendsto_const_div_atTop_nhds_zero_nat c).add
    (vanishing_div (h.vanishes hr) (by decide : 0 < 2)).cesaro).eventually_lt_const
      (show 0+0 < δ-(Z+2*u*ε) by linarith)
  filter_upwards [ht,eventually_gt_atTop 0] with N hn hn'
  rw [← div_eq_inv_mul,← add_div,div_lt_iff₀ (by positivity)] at hn
  refine (h.invoice N Z).trans_lt ?_
  unfold c at hn
  linarith only [hn]

end Pattern

lemma make (hu : 1 ≤ u) (he : 0 < ε) (hr : 0 < r) :
    ∃ b : Coin, ∃ t ≥ (0:ℝ), t ≤ r ∧ ∃ s : Tile (1/(2*u)) ε, Pattern u t s b := by
  have hu' : 0 < u := by linarith
  let q := min r 1
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨K,hK⟩ := exists_nat_gt (2*u/q^2)
  obtain ⟨s,hs⟩ := tiles (by positivity : 0 < 1/(2*u)) he K
  let t := √(2*u/s.U)
  have hU : (0:ℝ) < s.U := by exact_mod_cast s.Upos
  have h₀ : 0 ≤ t := by unfold t; positivity
  have ht : t ≤ q := by
    rw [show t = _ from rfl,Real.sqrt_le_iff]
    refine ⟨hq.le,?_⟩
    rw [div_le_iff₀ hU,mul_comm (q^2) (s.U:ℝ)]
    exact (div_le_iff₀ (by positivity : 0 < q^2)).mp (hK.le.trans (by exact_mod_cast hs))
  have hb : t ∈ Set.Icc (0:ℝ) 1 := ⟨h₀,ht.trans (min_le_right _ _)⟩
  refine ⟨rayCoin s.L s.S hb,t,h₀,ht.trans (min_le_left _ _),s,hu',?_,fun _ => rfl,?_⟩
  · exact Real.sq_sqrt (by positivity)
  field_simp
  norm_num

lemma supply (z : Params k g u Z) (hk : 0 < k) (hg : k < g)
    (hu : 1 ≤ u) (hz : 0 ≤ Z) (hd : Z < δ) :
    ∃ b : Coin, ∃ e : ℕ → ℝ, Tendsto b.p atTop (𝓝 0) ∧
      Enveloped (2*k+1) (2*g) b e ∧ ∀ᶠ N in atTop, ∑ n ∈ range N, e n < δ*N := by
  obtain ⟨s⟩ := scarce (show k ≤ g-1 by omega)
  have hu' : 0 < u := by linarith
  have he : 0 < (δ-Z)/(4*u) := div_pos (by linarith) (by positivity)
  have hr : 0 < min (z.p/2) (s.p/2) := lt_min (half_pos z.p0) (half_pos s.p0)
  obtain ⟨b,t,ht,hb,T,H⟩ := make hu he hr
  refine ⟨b,slope b u Z,H.vanishes ht,
    wrap z s hk (by omega) hu hz (fun i => (H.bounded ht i).trans hb) H.shield,H.cheap ht ?_⟩
  have hh : 2*u*((δ-Z)/(4*u)) = (δ-Z)/2 := by field_simp; ring
  linarith

end Erdos749.Moment.Prism
