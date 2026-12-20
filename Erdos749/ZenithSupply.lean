import Erdos749.ZenithWindow
import Erdos749.HorizonFailure

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Zenith

open Mosaic Quint Localize Sextet
variable {P X Y Z D A B U S T F J : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


open Prism
variable {η : ℝ}

lemma relax (hc : Control a δ ε) : Control a δ (δ^2/10000000000000000) := by
  have hh : ε ≤ δ^2/10000000000000000 := by linarith only [hc.margin]
  exact ⟨hc.toProfile,hc.positive.trans_le hh,by linarith,fun i => (hc.point i).trans hh,
    fun j => (hc.third j).trans hh,fun i hi => (hc.light i hi).trans hh⟩

/-- The very same kernel has a positive and a negative square regime.
The boundary between them is exponential in the early-cost onset. -/
theorem supply (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ B : ℝ, 1 < B ∧ ∀ s R N : ℕ, 1 ≤ s → 22 ≤ R →
      C*B^s*(R+1:ℝ)^2 ≤ N →
      ∃ (δ σ : ℝ) (a : Coin), Stock a s R δ σ ∧
        (∀ H : ℕ, C*span H ≤ N → ∀ P : M, Exposure.Polynomial 6 H P →
          0 ≤ Mosaic.E a R (range H) (P^2)) ∧
        (∀ H : ℕ, C*N < span H → Horizon.Negative a R H) ∧
        ∀ J : ℕ, N ≤ J → ∑ n ∈ range J, Shield.slack a δ n < η*J := by
  let δ := min (1/512) (η/200)
  let τ := δ^2/(16*(2*base)^24)
  let ε := τ^2/10000000000000000
  let u := 64^5/δ^2
  have hd : 0 < δ := by unfold δ;positivity
  have hd' : δ ≤ 1/512 := min_le_left _ _
  have hx : 1 ≤ 2*base := by linarith [base_large]
  have hx' : 0 < 2*base := by linarith
  have ht : 0 < τ := div_pos (by positivity) (mul_pos (by norm_num) (pow_pos hx' _))
  have hs' : τ ≤ δ := by
    unfold τ
    apply div_le_iff₀ (mul_pos (by norm_num) (pow_pos hx' _)) |>.mpr
    nlinarith [one_le_pow₀ hx (n := 24)]
  have hs : τ ≤ 1 := by linarith
  have hb : 16*τ*(2*base)^24 ≤ δ^2 := by
    unfold τ
    rw [mul_comm (16:ℝ),mul_assoc,div_mul_cancel₀ _ (by positivity)]
  have he : 0 < ε := by unfold ε;positivity
  have hε : 10000000000000000 * ε ≤ δ^2 := by
    unfold ε
    linarith only [pow_le_pow_left₀ ht.le hs' 2]
  have hu : 1 < u := (one_lt_div (by positivity : 0 < δ^2)).mpr (by nlinarith)
  have hu' : 0 < u := by linarith
  obtain ⟨z,_⟩ := tiles (by positivity : 0 < ε/2) (by positivity : 0 < δ^2) 1
  have hL : 0 < (z.L:ℝ) := by exact_mod_cast z.Lpos
  have hmar := margin_pos z.L ht
  let v := 6 + 16*(z.L:ℝ)/ε + margin z.L τ
  have hv : 6 ≤ v := by
    unfold v; exact le_trans (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right hmar.le)
  have hv' : 0 < v := by linarith
  let C := max ((2*v*z.L/δ)^2) (Horizon.horizon (4*z.L))
  have hC : (2*v*z.L/δ)^2 ≤ C := le_max_left _ _
  have hC' : 0 < C := lt_of_lt_of_le (by positivity) hC
  refine ⟨C,hC',u^2,by nlinarith,fun s R N h1 hr hN => ?_⟩
  have hN' := le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity)) hN
  let w := thickness δ z.L N
  have hw : v * (u^s * (R+1:ℝ)) ≤ w := by
    refine broad hd hL (by linarith) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu.le)
      (by simp)) ?_
    rw [mul_pow,← pow_mul u,mul_comm s 2,pow_mul,mul_assoc]
    convert hN' using 1
    ring
  have hvw : v ≤ w := (le_mul_of_one_le_right hv'.le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hu.le (n := s)) (by simp : (1:ℝ) ≤ R+1))).trans hw
  have hw' : 0 < (w:ℝ) := hv'.trans_le hvw
  have hf : 16*(z.L:ℝ)/ε < w := by
    apply lt_of_lt_of_le _ hvw
    unfold v;linarith [hmar]
  obtain ⟨a,t,r,ha,htile,hl,hh,hp⟩ :=
    Quint.supply_tile hd hd' he hε z w hf
  have hm : 6*(64^5/δ^2)^s*(R+1:ℝ) ≤ w := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ u^s*(R+1:ℝ))).trans hw
  have stock : Stock a s R δ (2/w) := ⟨⟨relax ha,by positivity,hp⟩,scale_room hd hw' hm⟩
  refine ⟨δ,2/w,a,stock,fun H hH P hP => ?_,fun H hH => ?_,fun J hJ => ?_⟩
  · have hq : margin z.L τ * √(span H) ≤ w := by
      have hh : margin z.L τ ≤ v := le_add_of_nonneg_left (by positivity)
      apply (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ √(span H))).trans
      apply broad hd hL (by linarith) (Real.one_le_sqrt.mpr (span_ge H))
      have hs' : 0 ≤ span H := zero_le_one.trans (span_ge H)
      rw [Real.sq_sqrt hs']
      exact le_trans (mul_le_mul_of_nonneg_right hC hs') hH
    exact window (stock_mono stock h1) hr ht hs hb ha (by unfold ε;linarith [sq_nonneg τ])
      (profile_price htile hl hh hd H) hq hP
  · have hh' : (w:ℝ)^2*z.L^2 ≤ N :=
      (narrow hd hL N).trans (mul_le_of_le_one_left (by positivity) (by nlinarith))
    exact Horizon.thick htile (by linarith) (by linarith) (by nlinarith) (by omega) hl hh hh'
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hH)
  have hJ' : (N:ℝ) ≤ J := by exact_mod_cast hJ
  have hJp : (0:ℝ) < J := lt_of_lt_of_le (by positivity) (hN.trans hJ')
  have hJq := (narrow hd hL N).trans (mul_le_mul_of_nonneg_left hJ' (sq_nonneg δ))
  exact (invoice ha.toFits htile hl hh hJq).trans_lt
    (mul_lt_mul_of_pos_right (by linarith only [hη,show δ ≤ η/200 from min_le_right _ _]) hJp)

end Erdos749.Moment.Zenith
