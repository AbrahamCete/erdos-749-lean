import Erdos749.CrownCell

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Crown

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


structure Overlay (a : Coin) (s R : ℕ) (δ σ τ : ℝ) : Prop
    extends Stock a s R δ σ where
  extra : 6*amt R σ (5*s) ≤ (δ^2)^s
  thin : 2^320*σ ≤ τ

lemma Overlay.tau_pos (h : Overlay a s R δ σ τ) : 0 < τ :=
  lt_of_lt_of_le (mul_pos (by norm_num) h.size_pos) h.thin

lemma mass_twelve (hs : Mosaic.Safe X) (hc : X.card ≤ 12) :
    (1/2:ℝ)^144 ≤ Mosaic.mass X := by
  have he : (values X).card ≤ 12*12 :=
    (card_image₂_le _ _ _).trans (Nat.mul_le_mul hc hc)
  apply (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) he).trans
  rw [← Finset.prod_const]
  exact prod_le_prod₀ (fun _ _ => by norm_num) (fun n _ => shade_pos (hs n))

lemma Overlay.lower (h : Overlay a s R δ σ τ) (ht : T ⊆ range L) (hs : T.card ≤ s)
    (hx : X ⊆ range L) (hd : D ⊆ range L) (ha : Disjoint D X)
    (hc : X.card + 8*T.card + D.card ≤ R) (hf : Mosaic.Safe X) (hu : X.card ≤ 12) :
    (1/2:ℝ)^145 * (δ^2)^s * wt a X ≤ Mosaic.E a R (range L) (atom T D X) := by
  have hg := atom_error h.toSparse h.small_loss ht hx hd ha hc
  have hh : 2 * (64^order T 0 * Mosaic.charge R σ D) ≤ (δ^2)^s := by
    apply le_trans _ h.extra
    have hh := charge_le (D := D) h.size_pos (show D.card ≤ R by omega)
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (64:ℝ)^order T 0))
      (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [mul_left_comm ((64:ℝ)^_),← amt,← mul_assoc]
    have hz := amt_le R h.size_pos (show order T 0 ≤ 5*s by unfold order;omega)
    linarith only [hz]
  have he := main_lower h.toSparse hs hf
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mass_twelve hf hu) (wt_pos a X)) (by positivity : 0 ≤ (δ^2)^s)
  change (δ^2)^s * (wt a X * _) ≤ (δ^2)^s * Mosaic.weight a X at hm
  linarith only [(abs_le.mp hg).1,he,hm,
    mul_le_mul_of_nonneg_right hh (weight_nonneg a X)]

set_option exponentiation.threshold 400 in
lemma Overlay.pay (h : Overlay a s R δ σ τ) :
    τ⁻¹ * (2^154*(2^12)^s*σ^2) ≤ (1/2:ℝ)^145 * (δ^2)^s := by
  have hp := h.size_pos
  have he : (2^12:ℝ)^s * σ ≤ (δ^2)^s := by
    apply le_trans _ h.room
    rw [amt,loss,pow_mul]
    have hn : σ ≤ (R+1:ℝ)*σ := by nlinarith [Nat.cast_nonneg (α := ℝ) R]
    have hu := mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num :
      (2^12:ℝ) ≤ 64^5) s) hn hp.le (by positivity)
    linarith only [hu,show (0:ℝ) ≤ (2^12:ℝ)^s*σ by positivity]
  rw [inv_mul_le_iff₀ h.tau_pos]
  have hl := mul_le_mul h.thin he (by positivity) h.tau_pos.le
  calc
    _ ≤ (1/2:ℝ)^145 * (2^320 * σ * ((2^12)^s * σ)) := by
      rw [show (1/2:ℝ)^145 * (2^320 * σ * ((2^12)^s * σ)) =
        ((1/2:ℝ)^145 * 2^320) * (2^12)^s * σ^2 by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (sq_nonneg _)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (1/2:ℝ)^145)).trans_eq (by ring)

lemma Overlay.cell_nonneg (h : Overlay a s R δ σ τ) (ht : T ⊆ range L) (hhT : T.card ≤ s)
    (hb : B ⊆ range L) (hs : B.card + 16*T.card ≤ R)
    (hf : F ⊆ range L) (hc : Mosaic.Safe F) : 0 ≤ law a R τ (range L) (cell T B F) := by
  rw [law_eval]
  by_cases hu : 12 < (baseSet T B F).card
  · rw [patch_none a _ hu,mul_zero,add_zero]
    exact h.toStock.cell_nonneg ht hhT hb hs hf hc
  have hx := chosen T B F
  have he : (1/2:ℝ)^145 * (δ^2)^s * wt a (baseSet T B F) ≤
      Mosaic.E a R (range L) (cell T B F) := by
    rw [cell_formula]
    apply h.lower ht hhT (hx.trans hf) (sdiff_subset.trans hb)
      (disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hi).2 (hx hj))
      (by have := chosen_size T B hc;omega) _ (by omega)
    exact fun n => (rmono hx n).trans (hc n)
  have hg := h.small_loss
  unfold loss at hg
  have hp := h.size_pos
  have hk : (B.card:ℝ) ≤ R := by exact_mod_cast (show B.card ≤ R by omega)
  have hh : (B.card:ℝ)*σ ≤ 1 := by nlinarith only [hp,hg,hk]
  have hs' : σ ≤ 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) R]
  have hw := (abs_le.mp (patch_bound h.toSparse hs' hhT hh (range L) F)).1
  linarith only [he,mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr h.tau_pos.le),
    mul_le_mul_of_nonneg_right h.pay (wt_pos a (baseSet T B F))]

end Erdos749.Moment.Crown
