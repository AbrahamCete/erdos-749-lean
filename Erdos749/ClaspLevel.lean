import Erdos749.ClaspPin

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

variable {d' : ℕ} {h : ℕ → ℝ} {η : ℝ}

/-- Cap eight with the order-six test at every two-bit assignment. -/
structure Level (s d L : ℕ) (h : ℕ → ℝ) (ψ : M →ₗ[ℝ] ℝ) : Prop
    extends toHalo : Halo.Level s d L h ψ where
  pins : ∀ {P : M}, Exposure.Polynomial 5 L P → ∀ e f : V, (e ∪ f).card ≤ 2 →
    0 ≤ ψ (P^2 * pin e f)

theorem Level.nonnegative (hψ : Level s d' N h ψ) (hp : Exposure.Polynomial 5 N q)
    (hc : ∀ e ∈ G, e.card ≤ 2) : 0 ≤ ψ (q^2 * score G) := by
  rw [score,Finset.mul_sum,map_sum]
  apply sum_nonneg
  intro e he
  rw [← pin_empty]
  exact hψ.pins hp e ∅ (by simpa using hc _ he)

lemma Level.strict_nonnegative (hψ : Level s d' N h ψ) (hp : Exposure.Polynomial 5 N q) (n) :
    0 ≤ ψ (q^2 * strict n) := by
  rw [← score_strict]
  exact hψ.nonnegative hp fun _ he => (strict_e he).le

theorem Level.table (hψ : Level s d' N h ψ) (hp : Exposure.Polynomial 5 N q)
    (hc : e.card ≤ 2) (c : M) (h0 : ∀ X ⊆ e, 0 ≤ c X) :
    0 ≤ ψ (q^2 * fun F : V => c (F ∩ e)) := by
  have hh : (fun F : V => c (F ∩ e)) = ∑ X ∈ e.powerset, c X • pin X (e \ X) := by
    funext F
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [sum_eq_single_of_mem (F ∩ e) (mem_powerset.mpr inter_subset_right)]
    · simpa only [pin,ite_true,mul_one] using show c (F ∩ e) =
        c (F ∩ e) * (if F ∩ e ⊆ F ∧ Disjoint (e \ (F ∩ e)) F then (1:ℝ) else 0) by
        rw [ite_eq_left ⟨inter_subset_left,disjoint_left.mpr fun i hi hiF =>
          (mem_sdiff.mp hi).2 (mem_inter.mpr ⟨hiF,(mem_sdiff.mp hi).1⟩)⟩,mul_one]
    intro X hx hne
    suffices ¬(X ⊆ F ∧ Disjoint (e \ X) F) by simp [pin,this]
    exact fun ⟨hs,hd⟩ => hne (Subset.antisymm (subset_inter hs (mem_powerset.mp hx))
      (fun i hi => by
        by_contra hn
        exact disjoint_left.mp hd (mem_sdiff.mpr ⟨(mem_inter.mp hi).2,hn⟩) (mem_inter.mp hi).1))
  rw [hh,Finset.mul_sum,map_sum]
  apply sum_nonneg
  intro X hx
  have hs := mem_powerset.mp hx
  rw [mul_smul_comm,map_smul,smul_eq_mul]
  exact mul_nonneg (h0 _ hs) (hψ.pins hp _ _ ((card_le_card (union_subset hs sdiff_subset)).trans hc))

theorem growing (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ B : ℝ, 1 < B ∧ ∀ s d : ℕ,
      ∃ (h : ℕ → ℝ) (ω : ℕ → M →ₗ[ℝ] ℝ), Projective ω ∧
        (∀ L, Level s d L h (ω L)) ∧
        ∀ J : ℕ, C*B^s*(d+17*s+41:ℝ)^2 ≤ J → ∑ n ∈ range J, h n < η*J := by
  obtain ⟨C,hC,B,hB,h⟩ := Crown.supply_for hη (fun x => x^4) (fun _ hx => by positivity)
  have hb : 0 < B := by linarith
  refine ⟨C*B^2,by positivity,B,hB,fun s d => ?_⟩
  let R := d+17*s+40
  have hR : 40 ≤ R := by unfold R;omega
  obtain ⟨δ,σ,τ,ρ,a,ha,hm,hp,he⟩ := h (s+2) R (by omega) (by omega)
  have hu : Uniform a R δ σ ρ τ := ⟨hp,stock_mono ha.toStock (by omega),hR,hm⟩
  refine ⟨Shield.slack a δ,fun L => Crown.law a R τ (range L),?_,
    fun L => ?_,fun J hJ => he J ?_⟩
  · exact fun _ _ h _ => Crown.projective a (range_mono h) _
  · have hl := ha.level (d := d) (by omega) (by unfold R;omega) (hp L)
    exact ⟨⟨⟨hl.toLevel,hl.quint,hl.support,hl.actual,
      fun T ht hs B hb hg => hl.patch T ht (by omega) B hb hg⟩,fun {_} hf => Crown.square_six (hp L) hf,
      fun {_} hf _ _ hs => hu.any hf hs⟩,
      fun {_} hf _ _ hc => conditioned hu hc hf⟩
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

end Erdos749.Moment.Clasp
