import Erdos749.VelaDemand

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

variable {h : ℕ → ℝ} {d' : ℕ} {η : ℝ}

lemma Level.diag5 (hp : Level s d' L h ψ) (hf : Exposure.Polynomial 5 L d) (n) :
    0 ≤ ψ (d^2 * Shield.D n) ∧ ψ (d^2 * Shield.D n) ≤ ψ (d^2) := by
  by_cases hn : n % 2 = 0
  · have hh : Shield.D n = Marked.test {n/2} := by
      ext F; simp [Shield.D,diag,hn,Marked.test]
    have hc : Clasp.pin ∅ {n/2} = 1 - Shield.D n := by
      rw [Clasp.pin_one,hh]
      rfl
    have hg := hp.pins hf ∅ {n/2} (by simp)
    rw [hc,mul_sub,mul_one,map_sub,sub_nonneg] at hg
    refine ⟨?_,hg⟩
    rw [hh,← Clasp.pin_empty]
    exact hp.pins hf _ _ (by simp)
  have he : Shield.D n = 0 := by ext; simp [Shield.D,diag,hn]
  rw [he,mul_zero,map_zero]
  exact ⟨le_rfl,hp.toMosaic.five hf⟩

theorem Level.hit5 (hp : Level s d' L h ψ) (hf : Exposure.Polynomial 5 L d) (hn : n < L) :
    (1-h n)*ψ (d^2) ≤ ψ (d^2 * Shield.hits8 n) ∧
      ψ (d^2 * Shield.hits8 n) ≤ 4 * ψ (d^2) := by
  refine ⟨?_,hp.toHalo.rounded hf n⟩
  rw [Shield.hits8,mul_add,map_add]
  exact (hp.cover5 hf n hn).trans (le_add_of_nonneg_right (hp.diag5 hf n).1)

theorem Level.ordered5 (hp : Level s d' L h ψ) (hf : Exposure.Polynomial 5 L d) (hn : n < L) :
    2*(1-h n)*ψ (d^2) ≤ ψ (fun F => d F^2 * (sumRep (↑F : Set ℕ) n:ℝ)) ∧
      ψ (fun F => d F^2 * (sumRep (↑F : Set ℕ) n:ℝ)) ≤ 8*ψ (d^2) := by
  refine ⟨?_,hp.toHalo.ordered_cap hf n⟩
  have he : (fun F => d F^2 * (sumRep (↑F : Set ℕ) n:ℝ)) =
      d^2 * strict n + d^2 * Shield.hits8 n := by
    funext F
    simp only [Pi.mul_apply,Pi.add_apply,Pi.pow_apply,Shield.hits8,strict,Shield.D,ordered]
    push_cast; ring
  rw [he,map_add]
  linarith only [hp.cover5 hf n hn,(hp.hit5 hf hn).1]

lemma raise_price (hb : 0 < β) (hh : 3*β ≤ η) (h0 : ∀ i, 0 ≤ h i)
    (ht : ∑ i ∈ range N, h i < β^3/64*N) :
    ∑ i ∈ range N, demand β (h i) < η*N := by
  apply lt_of_le_of_lt (sum_le_sum (s:=range N) fun i _ => demand_cost hb (h0 i))
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← Finset.mul_sum]
  have hc := mul_lt_mul_of_pos_left ht (by positivity : 0 < 64/β^2)
  rw [show 64/β^2*(β^3/64*N) = β*N by field_simp] at hc
  linarith only [hc,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) N)]

theorem growing (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ B : ℝ, 1 < B ∧ ∀ s d : ℕ,
      ∃ (h : ℕ → ℝ) (ω : ℕ → M →ₗ[ℝ] ℝ), Projective ω ∧
        (∀ L, Level s d L h (ω L)) ∧
        ∀ J : ℕ, C*B^s*(d+17*s+41:ℝ)^2 ≤ J → ∑ n ∈ range J, h n < η*J := by
  let β := min (1/2) (η/3)
  have hb : 0 < β := by unfold β;positivity
  have hb' : β ≤ 1/2 := min_le_left _ _
  have hx : 3*β ≤ η := by linarith only [show β ≤ η/3 from min_le_right _ _]
  obtain ⟨C,hC,B,hB,h⟩ := Crown.supply_for (by positivity : 0 < β^3/64)
    (fun x => β*x^4) (fun _ hx => by positivity)
  have hp : 0 < B := by linarith
  refine ⟨C*B^2,by positivity,B,hB,fun s d => ?_⟩
  let R := d+17*s+40
  have hR : 40 ≤ R := by unfold R;omega
  obtain ⟨δ,σ,τ,ρ,a,ha,hm,hp,he⟩ := h (s+2) R (by omega) (by omega)
  have hu : Uniform a R δ σ ρ τ := ⟨hp,stock_mono ha.toStock (by omega),hR,
    hm.trans (mul_le_of_le_one_left (by positivity) (by linarith))⟩
  refine ⟨fun n => demand β (Shield.slack a δ n),fun L => Crown.law a R τ (range L),?_,
    fun L => ?_,fun J hJ => raise_price hb hx (fun n => (ha.bounds n).1) (he J ?_)⟩
  · exact fun _ _ h _ => Crown.projective a (range_mono h) _
  · have hl := ha.level (d := d) (by omega) (by unfold R;omega) (hp L)
    exact qualify hu hb hb' hm ⟨⟨⟨hl.toLevel,hl.quint,hl.support,hl.actual,
      fun T ht hs B hb hg => hl.patch T ht (by omega) B hb hg⟩,fun {_} hf => Crown.square_six (hp L) hf,
      fun {_} hf _ _ hs => hu.any hf hs⟩,fun {_} hf _ _ hc => Clasp.conditioned hu hc hf⟩
  unfold R
  push_cast
  exact le_trans (le_of_eq (by ring)) hJ

theorem feasible (s d : ℕ) (hη : 0 < η) :
    ∃ (h : ℕ → ℝ) (ω : ℕ → M →ₗ[ℝ] ℝ), Projective ω ∧
      (∀ L, Level s d L h (ω L)) ∧
      ∀ᶠ N in atTop, ∑ n ∈ range N, h n < η*N := by
  obtain ⟨C,_,B,_,g⟩ := growing hη
  obtain ⟨h,ω,hw,hp,hc⟩ := g s d
  exact ⟨h,ω,hw,hp,(tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop _)).mono hc⟩

end Erdos749.Moment.Vela
