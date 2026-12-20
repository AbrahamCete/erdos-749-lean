import Erdos749.VelaClean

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

def tilt (n : ℕ) (β : ℝ) : M := strict n + (β-1) • (1:M)
def amplitude (ψ : M →ₗ[ℝ] ℝ) (q : M) : Matrix := fun X Y => ψ (q * Marked.test (X ∪ Y))

lemma table_prod (X Y : V) : Marked.test X * Marked.test Y = Marked.test (X ∪ Y) := by
  funext F
  by_cases hx : X ⊆ F <;> simp [Marked.test,union_subset_iff,hx]

lemma amplitudes (ψ : M →ₗ[ℝ] ℝ) (q : M) (C : Finset V) (b : M) :
    ψ (q * (Sextet.raw C b)^2) = check C b (amplitude ψ q) := by
  rw [sq,Sextet.raw,Finset.sum_mul]
  simp only [Finset.mul_sum,map_sum,check,amplitude,smul_mul_assoc,mul_smul_comm,map_smul,
    smul_eq_mul,table_prod]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma basic (h : Stocked a N R δ σ ρ K Ω τ)
    (hm : m < L) (hs : range N ⊆ range L) (hu : U ∈ six N) (b : M) :
    δ^4/2 * norm2 a (mini N m U) b ≤
      (2*K)^10 * Mosaic.E a R (range L) ((Sextet.raw (mini N m U) b)^2) := by
  have hh : Gate m L 1 := ⟨fun _ _ _ _ _ => rfl,fun _ _ => zero_le_one,fun _ _ _ => le_rfl⟩
  have hk := h.cap.kp
  have he := hh.expectation h.stock h.room hm hm hs hu b
  rw [one_mul] at he
  apply (mul_le_mul_of_nonneg_left (restore_mini h.cap.rates hu m b) (by positivity)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (2*K)^10)

lemma tested (h : Stocked a N R δ σ ρ K Ω τ)
    (hm : m < L) (hs : range N ⊆ range L) (hu : U ∈ six N) :
    PSD (mini N m U) (fun X Y => Mosaic.weight a (X ∪ Y)) := by
  intro b
  have hh := basic h hm hs hu b
  have hk := h.cap.kp
  have he : 0 ≤ Mosaic.E a R (range L) (1 * (Sextet.raw (mini N m U) b)^2) := by
    rw [one_mul]
    exact nonneg_of_mul_nonneg_right ((mul_nonneg (by positivity) (norm2_nn a _ _)).trans hh)
      (by positivity)
  rw [amplitudes] at he
  apply he.trans_eq
  refine sum_congr rfl fun X hx => sum_congr rfl fun Y hy => ?_
  have h1 := short_iff.mp (mini_sub _ _ _ hx)
  have h2 := short_iff.mp (mini_sub _ _ _ hy)
  rw [amplitude,one_mul,test_weight _ ((union_subset h1.1 h2.1).trans hs)
    (by have := card_union_le X Y; have := h.room;omega)]

lemma measured (h : Sparse a δ σ) (hx : X ∈ short N) (hy : Y ∈ short N)
    (hr : 12 ≤ R) (hs : range N ⊆ range L) (hn : n < L) (β : ℝ) :
    |amplitude (Mosaic.E a R (range L)) (tilt n β) X Y - drift a n β (X ∪ Y)| ≤
      2220*σ*wt a (X ∪ Y) := by
  have h1 := short_iff.mp hx
  have h2 := short_iff.mp hy
  have h3 := (union_subset h1.1 h2.1).trans hs
  have h4 := (card_union_le _ _).trans (Nat.add_le_add h1.2 h2.2)
  have hh := pulse h h3 hn h4 hr
  rw [amplitude,tilt,add_mul,map_add,smul_mul_assoc,one_mul,map_smul,smul_eq_mul,
    test_weight _ h3 (h4.trans (by omega)),drift]
  exact le_trans (le_of_eq (congrArg abs (by ring))) hh

end Erdos749.Moment.Vela
