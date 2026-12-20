import Erdos749.ClaspSpend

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

lemma patch (h : Capacity a (2*L+1) σ ρ K Ω) (hs : range N ⊆ range L)
    (hc : Chip n e) (he : e ⊆ range N) (b : M) :
    |Crown.patch a (range L) (Marked.test e * poly a (free N e) b * poly a (free N e) b)| ≤
      10^7*ρ*K^12*wt a e*norm2 a (free N e) b := by
  let ψ := Crown.patch a (range L)
  let f := fun X Y => |form a ψ (Marked.test e) X Y|
  have h₁ (X) (hx : X ∈ free N e) :
      ∑ Y ∈ free N e, f X Y ≤ 10^7*ρ*K^12*wt a e*wt a X := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (free_sub _ _)
      (fun _ _ _ => abs_nonneg _)) ?_
    apply (repair_row h hs hc (he.trans hs) (free_sub _ _ hx)).trans
    rw [show wt a (X ∪ e) = wt a X * wt a e from prod_union (free_iff.mp hx).2]
    exact le_of_eq (by ring)
  have h₂ (Y) (hy : Y ∈ free N e) :
      ∑ X ∈ free N e, f X Y ≤ 10^7*ρ*K^12*wt a e*wt a Y := by
    unfold f
    simp_rw [form_sym a _ _ _ Y]
    exact h₁ Y hy
  have hh := two_rows (f:=f) (fun _ _ => abs_nonneg _) h₁ h₂ b b 1
  rw [Halo.gram]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans _ (show ∑ X ∈ free N e, ∑ Y ∈ free N e, |b X*b Y| * f X Y ≤
      10^7*ρ*K^12*wt a e*norm2 a (free N e) b by linarith only [hh])
  refine sum_le_sum fun X _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun Y _ => ?_)
  rw [abs_mul]

theorem repaired (h : Uniform a R δ σ ρ τ) (hc : Chip n e) (he : e ⊆ range N)
    (hl : 2*N+1 ≤ L) (b : M) :
    τ * wt a e * norm2 a (free N e) b ≤
      Crown.law a R τ (range L) (Marked.test e * poly a (free N e) b * poly a (free N e) b) := by
  have hs : Stage a N R L n e δ σ ρ Zenith.base ((2*N+1:ℕ)+1:ℝ) τ :=
    ⟨h.stocked N,hl,hc,he⟩
  have hh := hs.coercive b
  have hu := h.reserves L
  have ht := hu.frame.pos
  have hr := hu.extra.rp
  have hk := hu.extra.kp
  have hx := norm2_nn a (free N e) b;have hw := wt_pos a e
  have h1 := mul_le_mul_of_nonneg_right hu.small (mul_nonneg hw hx)
  have h2 := mul_le_mul_of_nonneg_left hh ht.le
  have h3 := patch hu.extra hs.sub hc he b
  have h4 := mul_le_mul_of_nonneg_right (one_le_pow₀ (show 1 ≤ Zenith.base by
    linarith [base_large]) (n:=7)) (show 0 ≤ τ^2*wt a e*norm2 a (free N e) b by positivity)
  rw [Crown.law_eval]
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add,mul_inv_cancel_left₀ ht.ne']
  linarith only [h1,h2,(abs_le.mp h3).1,h4,show 0 ≤ ρ*Zenith.base^12*wt a e*norm2 a (free N e) b
    by positivity]

end Erdos749.Moment.Clasp
