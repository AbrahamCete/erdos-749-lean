import Erdos749.ZenithComplete
import Erdos749.ZenithCredit
import Erdos749.SextetWidth

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Zenith

open Mosaic Quint Localize Sextet
variable {P X Y Z D A B U S T F J : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


/-- A horizon-free constant. The harmonic second mass is now multiplied
by σ² before it has to fit in the budget. -/
def base : ℝ := 10000000000000000

lemma base_large : (10000000000000000:ℝ) ≤ base := le_rfl

theorem square_six (h : Stock a 1 R δ σ) (hr : 22 ≤ R)
    (ht : 0 < τ) (hs : τ ≤ 1) (hb : 16*τ*(2*base)^24 ≤ δ^2)
    (hc : Control a δ ε) (he : ε ≤ τ^2)
    (ho : 1 ≤ Ω) (h₂ : (∑ i ∈ range N, a.p i ^ 2) ≤ Ω)
    (hσ : σ ≤ τ^2) (hm : σ^2*Ω ≤ τ^2) {P : M}
    (hp : Exposure.Polynomial 6 N P) : 0 ≤ Mosaic.E a R (range N) (P^2) := by
  have hh : Capacity a N σ (τ^2) base Ω :=
    ⟨h.size_pos,hσ,pow_le_one₀ ht.le hs,base_large,ho,h.pointwise,hc.uniform,
      (hc.third N).trans he,h₂⟩
  have hf : Funded a N R δ σ (τ^2) (2*base) τ :=
    ⟨hh.rates,hh.credit (by omega) ht hs le_rfl hm,h,hr,ht,hs,le_rfl,hb⟩
  exact hf.square_six hp

def margin (L : ℕ) (τ : ℝ) := 2*(1+8*L)/τ^2

lemma margin_pos (L : ℕ) (ht : 0 < τ) : 0 < margin L τ := by unfold margin;positivity

lemma enough (ht : 0 < τ) (hs : τ ≤ 1) (hm : margin L τ * √(span N) ≤ m) :
    2/(m:ℝ) ≤ τ^2 ∧ (2/(m:ℝ))^2*((1+8*L)*span N) ≤ τ^2 := by
  have he : 1 ≤ √(span N) := Real.one_le_sqrt.mpr (span_ge N)
  have hh := span_ge N
  have hv := margin_pos L ht
  have hq : 0 < √(span N) := by linarith
  have hp : (0:ℝ) < m := lt_of_lt_of_le (mul_pos hv hq) hm
  have hy : 2/τ^2 ≤ margin L τ := by
    unfold margin;gcongr;linarith [Nat.cast_nonneg (α := ℝ) L]
  have hw : 2/τ^2 ≤ m := hy.trans ((le_mul_of_one_le_right hv.le he).trans hm)
  refine ⟨(div_le_iff₀ hp).mpr (by rw [div_le_iff₀ (by positivity)] at hw;linarith),?_⟩
  have hu : 2*√(span N) ≤ τ^2*m/(1+8*L) := by
    unfold margin at hm
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hm
    rw [le_div_iff₀ (by positivity)]
    linarith only [hm]
  rw [le_div_iff₀ (by positivity)] at hu
  have hu' := pow_le_pow_left₀ (by positivity) hu 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by linarith)] at hu'
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have hw1 := pow_le_one₀ ht.le hs (n := 2)
  have hw2 := show (1:ℝ) ≤ 1+8*L by simp
  have h1 := mul_le_mul_of_nonneg_right (le_self_pow₀ hw2 (by decide : 2 ≠ 0))
    (show 0 ≤ span N by linarith)
  have h2 := pow_le_pow_of_le_one (sq_nonneg τ) hw1 (by decide : 1 ≤ 2)
  linarith only [hu',h1,mul_le_mul_of_nonneg_right h2 (sq_nonneg (m:ℝ))]

lemma window (h : Stock a 1 R δ (2/m)) (hr : 22 ≤ R)
    (ht : 0 < τ) (hs : τ ≤ 1) (hb : 16*τ*(2*base)^24 ≤ δ^2)
    (hc : Control a δ ε) (he : ε ≤ τ^2)
    (h₂ : (∑ i ∈ range N, a.p i ^ 2) ≤ 8*L*log ((N:ℝ)+1))
    (hm : margin L τ * √(span N) ≤ m) {P : M}
    (hp : Exposure.Polynomial 6 N P) : 0 ≤ Mosaic.E a R (range N) (P^2) := by
  have hg := span_ge N
  obtain ⟨hσ,hm'⟩ := enough ht hs hm
  apply square_six h hr ht hs hb hc he _ _ hσ hm' hp
  · exact one_le_mul_of_one_le_of_one_le (by simp) hg
  apply h₂.trans
  unfold span at *
  linarith [Nat.cast_nonneg (α := ℝ) L]

end Erdos749.Moment.Zenith
