import Erdos749.ClaspPivot
import Erdos749.HaloCone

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

def free (N : ℕ) (e : V) := (short N).filter (fun X => Disjoint X e)
lemma free_iff : X ∈ free N e ↔ X ∈ short N ∧ Disjoint X e := mem_filter
lemma free_sub (N e) : free N e ⊆ short N := filter_subset _ _

structure Stage (a : Coin) (N R L n : ℕ) (e : V) (δ σ ρ K Ω τ : ℝ) : Prop where
  funds : Stocked a N R δ σ ρ K Ω τ
  extent : 2*N+1 ≤ L
  chip : Chip n e
  inside : e ⊆ range N

lemma Stage.room (h : Stage a N R L n e δ σ ρ K Ω τ) : 12 ≤ R :=
  (show 12 ≤ 40 by decide).trans h.funds.room
lemma Stage.sub (h : Stage a N R L n e δ σ ρ K Ω τ) : range N ⊆ range L :=
  range_mono (by have := h.extent;omega)

def fire (a : Coin) (R S n e X Y) :=
  if Burn (stem n X e) (Y \ (X ∪ e)) then |ink a R S e X Y| else 0

lemma fire_bound (a : Coin) (R S n e X Y) :
    0 ≤ fire a R S n e X Y ∧ fire a R S n e X Y ≤ |ink a R S e Y X| := by
  rw [ink_sym a R S e Y X,fire];split
  · exact ⟨abs_nonneg _,le_rfl⟩
  exact ⟨le_rfl,abs_nonneg _⟩

lemma Stage.row (h : Stage a N R L n e δ σ ρ K Ω τ)
    (hx : X ∈ free N e) (hc : C ⊆ free N e)
    (he : κ = ρ ∧ (∀ Y ∈ C, Burn (stem n X e) (Y \ (X ∪ e))) ∨ κ = 1) :
    ∑ Y ∈ C, |ink a R (range L) e X Y| ≤ κ * (wt a e * K^7) * wt a X := by
  have hh := Halo.invoice h.funds.cap h.room h.sub h.chip (h.inside.trans h.sub)
    (free_sub _ _ hx) (hc.trans (free_sub _ _)) he
  rw [show wt a (X ∪ e) = wt a X * wt a e from prod_union (free_iff.mp hx).2] at hh
  have hk := h.funds.cap.kp
  have hw := wt_pos a X; have hp := wt_pos a e
  have hu : 0 < κ := by rcases he with ⟨rfl,_⟩|rfl;exact h.funds.cap.rp;norm_num
  apply hh.trans
  linarith only [mul_le_mul_of_nonneg_right
    (by linarith [h.funds.cap.large] : 134217728 ≤ K)
    (show 0 ≤ κ*wt a X*wt a e*K^6 by positivity)]

lemma Stage.all_rows (h : Stage a N R L n e δ σ ρ K Ω τ)
    (hx : X ∈ free N e) (hc : C ⊆ free N e) :
    ∑ Y ∈ C, |ink a R (range L) e X Y| ≤ wt a e * K^7 * wt a X := by
  simpa only [one_mul] using h.row hx hc (Or.inr rfl)

lemma Stage.modulus (h : Stage a N R L n e δ σ ρ K Ω τ)
    (hc : C ⊆ free N e) (hg : G ⊆ free N e) (b c : M) :
    2*τ*|Mosaic.E a R (range L) (Marked.test e * poly a C b * poly a G c)| ≤
      wt a e * K^7 * norm2 a C b + τ^2 * (wt a e * K^7 * norm2 a G c) := by
  rw [Halo.gram]
  have h1 (X) (hx : X ∈ C) := h.all_rows (hc hx) hg
  have h2 (Y) (hy : Y ∈ G) :
      ∑ X ∈ C, |ink a R (range L) e X Y| ≤ wt a e * K^7 * wt a Y := by
    simp_rw [ink_sym a _ _ _ _ Y]
    exact h.all_rows (hg hy) hc
  refine le_trans ?_ (two_rows (f := fun X Y => |ink a R (range L) e X Y|)
    (fun _ _ => abs_nonneg _) h1 h2 b c τ)
  refine mul_le_mul_of_nonneg_left ?_ (by have := h.funds.pos;positivity)
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun X _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun Y _ => ?_)
  rw [abs_mul]
  exact le_rfl

lemma Stage.paid (h : Stage a N R L n e δ σ ρ K Ω τ) (b : M) :
    ∑ X ∈ free N e, ∑ Y ∈ free N e, |b X * b Y| * fire a R (range L) n e X Y ≤
      τ * wt a e * K^7 * norm2 a (free N e) b := by
  have h1 (X) (hx : X ∈ free N e) :
      ∑ Y ∈ free N e, fire a R (range L) n e X Y ≤ ρ*(wt a e * K^7)*wt a X := by
    unfold fire; rw [← sum_filter]
    exact h.row hx (filter_subset _ _) (Or.inl ⟨rfl,fun _ hy => (mem_filter.mp hy).2⟩)
  have h2 (Y) (hy : Y ∈ free N e) :
      ∑ X ∈ free N e, fire a R (range L) n e X Y ≤ wt a e * K^7 * wt a Y :=
    (sum_le_sum fun X _ => (fire_bound a R _ _ _ X Y).2).trans (h.all_rows hy (subset_refl _))
  have hh := two_rows (fun X Y => (fire_bound a R (range L) n e X Y).1) h1 h2 b b τ
  have hk := h.funds.cap.kp;have hτ := h.funds.pos
  have hw := norm2_nn a (free N e) b;have hwe := wt_pos a e
  apply le_of_mul_le_mul_left _ (show 0 < 2*τ by positivity)
  apply hh.trans
  linarith only [mul_le_mul_of_nonneg_right h.funds.thin
    (show 0 ≤ wt a e*K^7*norm2 a (free N e) b by positivity)]

end Erdos749.Moment.Clasp
