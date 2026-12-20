import Erdos749.SextetSupply

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Sextet

open Mosaic Quint Localize
variable {s d H L N J : ℕ} {h : ℕ → ℝ} {ψ : M →ₗ[ℝ] ℝ} {f : M} {b η : ℝ}

theorem growing (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ B : ℝ, 1 < B ∧ ∀ s d N : ℕ, C*B^s*(d+17*s+23:ℝ)^2 ≤ N →
      ∃ (h : ℕ → ℝ) (ω : ℕ → M →ₗ[ℝ] ℝ), Projective ω ∧
        (∀ L, Mosaic.Level s d L h (ω L)) ∧
        (∀ H : ℕ, C*span H^96 ≤ N → ∀ P : M, Exposure.Polynomial 6 H P → 0 ≤ ω H (P^2)) ∧
        ∀ J : ℕ, N ≤ J → ∑ n ∈ range J, h n < η*J := by
  obtain ⟨C,hC,B,hB,h⟩ := supply hη
  have hb : 0 < B := by linarith
  refine ⟨C*B,by positivity,B,hB,fun s d N hN => ?_⟩
  have hn : C*B^(s+1)*((d+17*s+22:ℕ)+1:ℝ)^2 ≤ N := by
    push_cast
    apply le_trans _ hN
    exact le_of_eq (by ring)
  obtain ⟨δ,σ,a,ha,hp,he⟩ := h (s+1) (d+17*s+22) N (by omega) (by omega) hn
  refine ⟨Shield.slack a δ,fun L => Mosaic.E a (d+17*s+22) (range L),?_,
    (stock_mono ha (Nat.le_succ s)).level (by omega) (by omega),fun H hH => hp H ?_,he⟩
  · exact fun _ _ h _ => projective a (range_mono h) _
  exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le hB.le)
    (by positivity : 0 ≤ span H^96)).trans hH

lemma window {C : ℝ} (hC : 0 < C) : ∀ᶠ N : ℕ in atTop, C * span N^96 ≤ N := by
  let f : ℕ → ℝ := fun N => exp 1*((N:ℝ)+1)
  have ht : Tendsto f atTop atTop :=
    Tendsto.const_mul_atTop (exp_pos _) (tendsto_atTop_mono (fun n : ℕ => show (n:ℝ) ≤ n+1 by linarith)
      tendsto_natCast_atTop_atTop)
  have he : ∀ᶠ N : ℕ in atTop, 1 ≤ (N:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [ht.eventually ((Real.isLittleO_pow_log_id_atTop (n := 96)).def
    (by positivity : 0 < 1/(2*C*exp 1))),he] with N hn hn'
  have hf : 0 ≤ f N := by unfold f;positivity
  have hl : log (f N) = span N := by
    rw [show f N = exp 1*((N:ℝ)+1) from rfl,log_mul (exp_pos _).ne' (by positivity),log_exp]
    rfl
  change ‖log (f N) ^ 96‖ ≤ 1/(2*C*exp 1) * ‖f N‖ at hn
  rw [hl,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg hf,
    div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)] at hn
  apply le_of_mul_le_mul_left _ (exp_pos 1)
  unfold f at hn
  linarith only [hn,mul_le_mul_of_nonneg_left hn' (exp_pos 1).le]

/-- At the natural horizon s can grow logarithmically and d like a small
multiple of √N for fixed s, all together with the full sixth square level. -/
theorem feasible (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ B : ℝ, 1 < B ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s d : ℕ, C*B^s*(d+17*s+23:ℝ)^2 ≤ N →
        ∃ (h : ℕ → ℝ) (ψ : M →ₗ[ℝ] ℝ), Mosaic.Level s d N h ψ ∧
          (∀ P : M, Exposure.Polynomial 6 N P → 0 ≤ ψ (P^2)) ∧
          ∑ n ∈ range N, h n < η*N := by
  obtain ⟨C,hC,B,hB,h⟩ := growing hη
  refine ⟨C,hC,B,hB,?_⟩
  filter_upwards [window hC] with N hh s d hN
  obtain ⟨h,ω,_,hp,hs,he⟩ := h s d N hN
  exact ⟨h,ω N,hp N,hs _ hh,he _ le_rfl⟩

end Erdos749.Moment.Sextet
