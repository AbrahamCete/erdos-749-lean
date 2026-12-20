import Erdos749.SextetWidth

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Sextet

open Mosaic Quint Localize
variable {P X Y Z D A B U S T F J : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {b c : M} {τ : ℝ}

open Prism
variable {η : ℝ}

/-- Given the lower endpoint N of the low-cost regime, the same functional
works at every larger prefix. Degree-six positivity holds up to a stretched
exponential in N, independently of the size of the patch tests. -/
theorem supply (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ B : ℝ, 1 < B ∧ ∀ s R N : ℕ, 1 ≤ s → 22 ≤ R →
      C*B^s*(R+1:ℝ)^2 ≤ N →
      ∃ (δ σ : ℝ) (a : Coin), Stock a s R δ σ ∧
        (∀ H : ℕ, C*span H^96 ≤ N → ∀ P : M, Exposure.Polynomial 6 H P →
          0 ≤ Mosaic.E a R (range H) (P^2)) ∧
        ∀ J : ℕ, N ≤ J → ∑ n ∈ range J, Shield.slack a δ n < η*J := by
  let δ := min (1/512) (η/200)
  let ε := δ^2/10000000000000000
  let u := 64^5/δ^2
  have hd : 0 < δ := by unfold δ;positivity
  have hd' : δ ≤ 1/512 := min_le_left _ _
  have he : 0 < ε := by unfold ε;positivity
  have hu : 1 < u := (one_lt_div (by positivity : 0 < δ^2)).mpr (by nlinarith)
  have hu' : 0 < u := by linarith
  obtain ⟨z,_⟩ := tiles (by positivity : 0 < ε/2) (by positivity : 0 < δ^2) 1
  have hL : 0 < (z.L:ℝ) := by exact_mod_cast z.Lpos
  let τ := δ^2/(16*(rate z.L)^24)
  have hk : 1 ≤ rate z.L := by linarith [rate_ge z.L]
  have hk' : 0 < rate z.L := by linarith
  have ht : 0 < τ := by unfold τ;positivity
  have hs : τ ≤ 1 := div_le_one_of_le₀ (by nlinarith [one_le_pow₀ hk (n := 24)])
    (by positivity)
  have hb : 16*τ*(rate z.L)^24 ≤ δ^2 := by
    unfold τ;field_simp;exact le_rfl
  let v := 6 + 16*(z.L:ℝ)/ε + 2/τ^2
  have hv : 6 ≤ v := by
    unfold v; exact le_trans (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity))
  have hv' : 0 < v := by linarith
  refine ⟨(2*v*z.L/δ)^2,by positivity,u^2,by nlinarith,fun s R N h1 hr hN => ?_⟩
  let w := thickness δ z.L N
  have hw : v * (u^s * (R+1:ℝ)) ≤ w := by
    refine broad hd hL (by linarith) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu.le)
      (by simp)) ?_
    rw [mul_pow,← pow_mul u,mul_comm s 2,pow_mul,mul_assoc]
    convert hN using 1
    ring
  have hvw : v ≤ w := (le_mul_of_one_le_right hv'.le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hu.le (n := s)) (by simp : (1:ℝ) ≤ R+1))).trans hw
  have hw' : 0 < (w:ℝ) := hv'.trans_le hvw
  have hf : 16*(z.L:ℝ)/ε < w := by
    apply lt_of_lt_of_le _ hvw
    unfold v;linarith [show 0 < 2/τ^2 by positivity]
  obtain ⟨a,t,r,ha,htile,hl,hh,hp⟩ :=
    Quint.supply_tile hd hd' he (by unfold ε;linarith) z w hf
  have hm : 6*(64^5/δ^2)^s*(R+1:ℝ) ≤ w := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ u^s*(R+1:ℝ))).trans hw
  have stock : Stock a s R δ (2/w) := ⟨⟨ha,by positivity,hp⟩,scale_room hd hw' hm⟩
  refine ⟨δ,2/w,a,stock,fun H hH P hP => ?_,fun J hJ => ?_⟩
  · have hq : 2/τ^2*span H^48 ≤ w := by
      have hh : 2/τ^2 ≤ v := le_add_of_nonneg_left (by positivity)
      apply (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ span H^48)).trans
      apply broad hd hL (by linarith) (one_le_pow₀ (span_ge H))
      rwa [← pow_mul,show 48*2=(96:ℕ) by decide]
    exact square_six (make_ready (stock_mono stock h1) hr
      (profile_price htile hl hh hd H) ht hs hb hq) hP
  have hJ' : (N:ℝ) ≤ J := by exact_mod_cast hJ
  have hJp : (0:ℝ) < J := lt_of_lt_of_le (by positivity) (hN.trans hJ')
  have hJq := (narrow hd hL N).trans (mul_le_mul_of_nonneg_left hJ' (sq_nonneg δ))
  exact (invoice ha.toFits htile hl hh hJq).trans_lt
    (mul_lt_mul_of_pos_right (by linarith only [hη,show δ ≤ η/200 from min_le_right _ _]) hJp)

end Erdos749.Moment.Sextet
