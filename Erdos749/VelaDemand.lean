import Erdos749.VelaMargin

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

/-- Enlarge the old scalar miss budget, paying one on rare exceptional
targets and a small uniform amount on all remaining targets. -/
def demand (β x : ℝ) := if 64*x ≤ β^2 then 2*β else 1

lemma demand_bounds (hp : 0 < β) (hb : β ≤ 1/2) {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) :
    x ≤ demand β x ∧ demand β x ≤ 1 := by
  unfold demand
  split
  next ht => constructor <;> nlinarith only [ht,hp,hb]
  exact ⟨hx.2,le_rfl⟩

lemma demand_cost (hp : 0 < β) {x : ℝ} (hx : 0 ≤ x) :
    demand β x ≤ 2*β + 64/β^2*x := by
  unfold demand
  split
  · exact le_add_of_nonneg_right (by positivity)
  next ht =>
    rw [div_mul_eq_mul_div]
    exact (one_le_div (by positivity)).mpr (not_le.mp ht).le |>.trans
      (le_add_of_nonneg_left (by positivity))

lemma demand_band (st : Uniform a R δ σ ρ τ) (hp : 0 < β) (hb : β ≤ 1/2)
    (hx : 64*Shield.slack a δ n ≤ β^2) : Band (a.total n) β := by
  have ht := st.stock.total n
  have hu := st.stock.pos
  refine ⟨hp,by linarith,by linarith,?_⟩
  unfold Shield.slack at hx
  split at hx
  next hh => linarith
  nlinarith only [hx,hp,hb]

structure Level (s d L : ℕ) (h : ℕ → ℝ) (ψ : M →ₗ[ℝ] ℝ) : Prop
    extends toClasp : Clasp.Level s d L h ψ where
  cover5 : ∀ {P}, Exposure.Polynomial 5 L P → ∀ n < L,
    (1-h n)*ψ (P^2) ≤ ψ (P^2 * strict n)

variable {h g : ℕ → ℝ} {d' : ℕ}

lemma enlarge (hψ : Clasp.Level s d' N h ψ) (hc : ∀ n, h n ≤ g n ∧ g n ≤ 1) :
    Clasp.Level s d' N g ψ := by
  have he : Shield.Level N g ψ := by
    refine ⟨⟨hψ.respects,hψ.unit,fun n => ⟨(hψ.slack n).1.trans (hc n).1,(hc n).2⟩,hψ.square,
      hψ.lower,hψ.upper,?_⟩,hψ.even,hψ.diagonal,?_⟩
    · intro P hp n hn
      have hh := hψ.cover hp n hn
      exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (hc n).1 1)
        (by linarith only [hψ.lower hp 0,hψ.upper hp 0])).trans hh
    intro n hn
    obtain ⟨v,hv,he,hf⟩ := hψ.local_law n hn
    exact ⟨v,hv,he.trans (hc n).1,hf⟩
  exact ⟨⟨⟨he,hψ.quint,hψ.support,fun n hn => ⟨(hψ.actual n hn).1,
    (hψ.actual n hn).2.trans (hc n).1⟩,hψ.patch⟩,hψ.sixth,hψ.fifth⟩,hψ.pins⟩

lemma qualify (st : Uniform a R δ σ ρ τ) (hp : 0 < β) (hb : β ≤ 1/2)
    (hm : 16*τ*(2*Zenith.base)^24 ≤ β*δ^4)
    (hψ : Clasp.Level s d' L (Shield.slack a δ) (Crown.law a R τ (range L))) :
    Level s d' L (fun n => demand β (Shield.slack a δ n)) (Crown.law a R τ (range L)) := by
  refine ⟨enlarge hψ (fun n => demand_bounds hp hb (hψ.slack n)),?_⟩
  intro P hP n hn
  dsimp only [demand]
  split
  next hx =>
    have hh := band_cover (demand_band st hp hb hx) st hm hn hP
    rw [tilt,mul_add,mul_smul_comm,mul_one,map_add,map_smul,smul_eq_mul] at hh
    linarith only [hh]
  rw [sub_self,zero_mul]
  exact hψ.strict_nonnegative hP n

end Erdos749.Moment.Vela
