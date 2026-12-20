import Erdos749.HaloPatch
import Erdos749.HaloSchur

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

lemma repair_row (h : Capacity a (2*L+1) σ ρ K Ω)
    (hs : range N ⊆ range L) (hc : Chip n e) (he : e ⊆ range L) (hx : X ∈ short N) :
    ∑ Y ∈ short N, |form a (Crown.patch a (range L)) (Marked.test e) X Y| ≤
      10^7*ρ*K^12*wt a (X ∪ e) := by
  have he2 := hc.small
  obtain ⟨hx',hx5⟩ := short_iff.mp hx
  have h7 : (X ∪ e).card ≤ 7 := (card_union_le _ _).trans (by omega)
  have hw := wt_pos a (X ∪ e)
  have hh (Y) (hy : Y ∈ short N) :
      |form a (Crown.patch a (range L)) (Marked.test e) X Y| ≤
        wt a (X ∪ e) * (4096 * Crown.bill a L 7 (X ∪ e) Y) := by
    obtain ⟨hy,h5⟩ := short_iff.mp hy
    rw [form,patch_both a _ (by omega)]
    exact patch_price a (union_subset (hx'.trans hs) he) (hy.trans hs) h7 h5
  apply (sum_le_sum hh).trans
  rw [← mul_sum,← mul_sum]
  have hi := Crown.packages_bound h (h7.trans (by decide)) (k:=7) (by decide) (short N)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 4096))
    hw).trans
  have hr := h.rp; have hk := h.kp
  linarith only [show 0 ≤ wt a (X ∪ e) * ρ * K^12 by positivity]

lemma Line.repair (hl : Line n (range L) G c) (h : Capacity a (2*L+1) σ ρ K Ω)
    (hs : range N ⊆ range L) (hx : X ∈ short N) :
    ∑ Y ∈ short N, |form a (Crown.patch a (range L)) (panel G c) X Y| ≤
      10^9*ρ*K^12*wt a X := by
  let ψ := Crown.patch a (range L)
  have hu (X Y) : form a ψ (panel G c) X Y =
      ∑ e ∈ G, c e * form a ψ (Marked.test e) X Y := by
    rw [form,panel,Finset.sum_mul,Finset.sum_mul,map_sum]
    simp only [smul_mul_assoc,map_smul,smul_eq_mul,form]
  have hw := wt_pos a X; have hr := h.rp; have hk := h.kp
  have hb (Y) (_ : Y ∈ short N) : |form a ψ (panel G c) X Y| ≤
      ∑ e ∈ G, 4 * |form a ψ (Marked.test e) X Y| := by
    rw [hu]
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun e he => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hl.price _ he) (abs_nonneg _)
  apply (sum_le_sum hb).trans
  rw [sum_comm]
  simp only [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (fun e he =>
    repair_row h hs (hl.shape e he) (hl.inside e he) hx)) (by norm_num : (0:ℝ) ≤ 4)).trans
  rw [← mul_sum,← mul_assoc]
  apply (mul_le_mul_of_nonneg_left (hl.total h (short_iff.mp hx).2) (by positivity)).trans
  linarith only [show 0 ≤ wt a X * ρ * K^12 by positivity]

theorem Line.patch_bound (hl : Line n (range L) G c) (h : Capacity a (2*L+1) σ ρ K Ω)
    (hs : range N ⊆ range L) (b : M) :
    |Crown.patch a (range L) (panel G c * poly a (short N) b * poly a (short N) b)| ≤
      10^9*ρ*K^12*norm2 a (short N) b := by
  let ψ := Crown.patch a (range L)
  let f := fun X Y => |form a ψ (panel G c) X Y|
  have h₁ (X) (hx : X ∈ short N) := hl.repair h hs hx
  have h₂ (Y) (hy : Y ∈ short N) : ∑ X ∈ short N, f X Y ≤ 10^9*ρ*K^12*wt a Y := by
    unfold f
    simp_rw [form_sym a _ _ _ Y]
    exact h₁ Y hy
  have hh := two_rows (f:=f) (fun _ _ => abs_nonneg _) h₁ h₂ b b 1
  rw [gram]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans _ (show ∑ X ∈ short N, ∑ Y ∈ short N, |b X*b Y| * f X Y ≤
      10^9*ρ*K^12*norm2 a (short N) b by linarith only [hh])
  refine sum_le_sum fun _ _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => ?_)
  rw [abs_mul]

end Erdos749.Moment.Halo
