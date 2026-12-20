import Erdos749.HaloRows

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Halo

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}
  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c d q : M} {τ : ℝ}
  {e f W G₀ X₀ Y₀ : V} {u v t : ℕ} {ψ : M →ₗ[ℝ] ℝ}

def form (a : Coin) (ψ : M →ₗ[ℝ] ℝ) (q : M) (X Y : V) :=
  ψ (q * wick a X * wick a Y)

lemma form_sym (a : Coin) (ψ q X Y) : form a ψ q X Y = form a ψ q Y X := by
  rw [form,form,mul_right_comm]

lemma gram (a : Coin) (ψ : M →ₗ[ℝ] ℝ) (q C G b c) :
    ψ (q * poly a C b * poly a G c) =
      ∑ X ∈ C, ∑ Y ∈ G, b X * c Y * form a ψ q X Y := by
  rw [Sextet.poly,Sextet.poly,Finset.mul_sum C,Finset.sum_mul,map_sum]
  refine sum_congr rfl fun X _ => ?_
  rw [Finset.mul_sum,map_sum]
  refine sum_congr rfl fun Y _ => ?_
  simp only [mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul,form]
  ring

lemma line_form (a : Coin) (R S G c X Y) :
    form a (Mosaic.E a R S) (panel G c) X Y = ∑ e ∈ G, c e * ink a R S e X Y := by
  rw [form,panel,Finset.sum_mul,Finset.sum_mul,map_sum]
  simp only [smul_mul_assoc,map_smul,smul_eq_mul,ink]

lemma Line.bound (hl : Line n S G c) (a : Coin) (R X Y) :
    |form a (Mosaic.E a R S) (panel G c) X Y| ≤ cost a R S G X Y := by
  rw [line_form]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun e he => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hl.price e he) (abs_nonneg _)

lemma Line.off (hl : Line n S G c) (a : Coin) (hr : 12 ≤ R)
    (hs : range N ⊆ S) (hx : X ∈ short N) (hy : Y ∈ short N)
    (hne : route n Y ≠ route n X) :
    |form a (Mosaic.E a R S) (panel G c) X Y| ≤ fees a R S G n X Y + fees a R S G n Y X := by
  rw [line_form,fees,fees,← sum_add_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun e he => ?_
  rw [abs_mul,ink_sym a R S e Y X]
  have hi := hl.price e he
  by_cases hu : bad n X Y e
  · rw [ite_eq_left hu]
    apply le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right hi (abs_nonneg _))
    split <;> positivity
  by_cases hv : bad n Y X e
  · rw [ite_eq_right hu,ite_eq_left hv,zero_add]
    exact mul_le_mul_of_nonneg_right hi (abs_nonneg _)
  rw [ite_eq_right hu,ite_eq_right hv]
  by_cases hz : ink a R S e X Y = 0
  · simp [hz]
  exfalso
  have hc := hl.shape e he; have ht := hl.inside e he
  have h1 := (short_iff.mp hx).2; have h2 := (short_iff.mp hy).2
  have h : Stable n X Y e :=
    ⟨⟨⟨h1,h2,hc,fun h => hu (Or.inr h),ink_links hr hs hc ht hx hy hz⟩,fun h => hu (Or.inl h)⟩,
     ⟨⟨h2,h1,hc,fun h => hv (Or.inr h),ink_links hr hs hc ht hy hx
       (by rwa [ink_sym])⟩,fun h => hv (Or.inl h)⟩⟩
  exact hne h.same.symm

lemma Line.row (hl : Line n S G c) (h : Capacity a N σ ρ K Ω) (hr : 12 ≤ R)
    (hs : range N ⊆ S) (hx : X ∈ short N) (hc : C ⊆ short N) :
    ∑ Y ∈ C, |form a (Mosaic.E a R S) (panel G c) X Y| ≤ K^7 * wt a X := by
  apply (sum_le_sum_of_subset_of_nonneg hc (fun _ _ _ => abs_nonneg _)).trans
  exact (sum_le_sum fun _ _ => hl.bound a R _ _).trans (hl.max_row h hr hs hx)

lemma Line.modulus (hl : Line n S G c) (h : Capacity a N σ ρ K Ω) (hr : 12 ≤ R)
    (hs : range N ⊆ S) (hc : C ⊆ short N) (he : E ⊆ short N) (b d : M) (ht : 0 ≤ τ) :
    2*τ*|Mosaic.E a R S (panel G c * poly a C b * poly a E d)| ≤
      K^7 * norm2 a C b + τ^2 * (K^7 * norm2 a E d) := by
  rw [gram]
  have h1 (X) (hx : X ∈ C) := hl.row h hr hs (hc hx) he
  have h2 (Y) (hy : Y ∈ E) :
      ∑ X ∈ C, |form a (Mosaic.E a R S) (panel G c) X Y| ≤ K^7 * wt a Y := by
    simp_rw [form_sym a _ _ _ Y]
    exact hl.row h hr hs (he hy) hc
  refine le_trans ?_ (two_rows (f := fun X Y => |form a (Mosaic.E a R S) (panel G c) X Y|)
    (fun _ _ => abs_nonneg _) h1 h2 b d τ)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun X _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun Y _ => ?_)
  rw [abs_mul]

end Erdos749.Moment.Halo
