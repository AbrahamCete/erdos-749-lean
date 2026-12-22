import Erdos749.EstuaryDraw

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Estuary
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {N₀ : Ω → Finset Ω}
variable {Ξ Ζ : Type} [Fintype Ξ] [Fintype Ζ] [Nonempty Ζ]

variable (G : Ξ → Ζ → Ω → Finset Ω)

lemma coupons (m : ℕ) : ∑ j ∈ range m, (1/8:ℝ)^(j+1) ≤ 1/4 := by
  simp_rw [pow_succ]
  rw [← sum_mul,geom_sum_eq (by norm_num)]
  have hp := show (0:ℝ) ≤ (1/8:ℝ)^m by positivity
  rw [show (1/8:ℝ)-1 = -7/8 by norm_num]
  generalize (1/8:ℝ)^m = y at hp ⊢
  ring_nf
  linarith

omit [Fintype Ξ] [Nonempty Ζ] in
lemma total (hc : Fintype.card Ω = K^2*d) (hb : ∀ σ z, Balanced (G σ z) d) (σ : Ξ) :
    ∑ D, toll G K σ D ≤
      (1/4:ℝ) * (Fintype.card Ζ * (Fintype.card (Draw Ω (track K)):ℝ)) := by
  unfold toll
  rw [Finset.sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right (coupons (K/16)) (by positivity))
  rw [sum_mul]
  exact sum_le_sum (fun _ hi => charge_total G hc hb σ hi)

def deficient (K : ℕ) (D : Draw Ω (track K)) :=
  univ.filter (fun σ => (Fintype.card Ζ:ℝ) < toll G K σ D)

omit [Fintype Ω] [Nonempty Ω] [Nonempty Ζ] in
lemma charge_short (D : Draw Ω (track K)) :
    ((deficient G K D).card:ℝ) * Fintype.card Ζ ≤ ∑ σ, toll G K σ D := by
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum (fun i hi => (mem_filter.mp hi).2.le)) ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => toll_nonneg ..)

/-- One list of samples for both shores. At least three quarters of
the auxiliary phases are simultaneously good at every prefix budget. -/
theorem draw (hc : Fintype.card Ω = K^2*d) (hb : ∀ σ z, Balanced (G σ z) d) :
    ∃ D : Draw Ω (track K), 4*(deficient G K D).card ≤ Fintype.card Ξ := by
  have hh : ∑ D : Draw Ω (track K), ((deficient G K D).card:ℝ)*Fintype.card Ζ ≤
      ∑ _D : Draw Ω (track K), (Fintype.card Ξ:ℝ)/4*Fintype.card Ζ := by
    refine le_trans (sum_le_sum fun i _ => charge_short G i) ?_
    rw [Finset.sum_comm]
    refine le_trans (sum_le_sum (fun i _ => total G hc hb i)) ?_
    rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_univ,card_univ]
    exact le_of_eq (by ring)
  obtain ⟨D,_,hD⟩ := exists_le_of_sum_le univ_nonempty hh
  have h := le_of_mul_le_mul_right hD (by positivity : 0 < (Fintype.card Ζ:ℝ))
  exact ⟨D, by exact_mod_cast (show 4*((deficient G K D).card:ℝ) ≤ Fintype.card Ξ by linarith)⟩

def shade (k : ℕ) : ℝ := exp (-(k:ℝ)^2)

omit [Fintype Ω] [Nonempty Ω] [Nonempty Ζ] in
lemma paid {σ : Ξ} {D : Draw Ω (track K)} (hg : σ ∉ deficient G K D)
    (hk : 1 ≤ k) (hu : 16*k ≤ K) :
    ((univ.filter fun z => Away k K (G σ z) D).card:ℝ) ≤ shade k * Fintype.card Ζ := by
  have hh : charge G K k σ D ≤ toll G K σ D := by
    apply le_trans _ (single_le_sum (f:=fun i => charge G K (i+1) σ D)
      (fun i _ => charge_nonneg ..) (mem_range.mpr (by omega : k-1 < K/16)))
    rw [Nat.sub_add_cancel hk]
  have h : toll G K σ D ≤ Fintype.card Ζ := by simpa [deficient] using hg
  rw [shade,exp_neg,le_inv_mul_iff₀ (exp_pos _)]
  simpa only [charge,debt,sum_boole] using hh.trans h

end Erdos749.Estuary
