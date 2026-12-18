import Erdos749.BranchSyndetic

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Projection

variable {F G : Finset ℕ} {p q a b k s D T : ℕ}

variable {L : Finset ℕ} {R n r : ℕ} {Z : ℕ → Finset ℕ} {E M θ ε δ : ℝ}

/-!
Two variants of the zero upper-density obstruction. One allows a small
fixed fraction of a level to be new. The other allows any number of new
points that is little-o of the square-root scale.
-/

variable {A : Set ℕ}

theorem relative_zero (L : Finset ℕ) (R : ℕ) (hp : 1 < p)
    (h : ((Nat.cast (R := ℝ) ∘ sumRep A) ≪ (fun _ => (1:ℝ)))) :
    ∃ δ : ℝ, 0 < δ ∧
      ((∀ᶠ j in atTop, Step (levels A p) L R (δ*(levels A p (j+1)).card) j) →
        (A+A).upperDensity = 0) := by
  obtain ⟨δ,hd,hw⟩ := affine_subpower L R hp h (by decide : 0 < 3)
  refine ⟨δ,hd,?_⟩
  intro hs
  obtain ⟨_,he⟩ := hw hs
  exact (subpower_zero A he).limsup_eq

lemma small_levels_zero (hp : 1 < p)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ((levels A p n).card:ℝ) < ε*√(p:ℝ)^n) :
    Tendsto (fun n => (A+A).partialDensity Set.univ n) atTop (nhds 0) := by
  simp only [partial_eq]
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (div_nonneg (preCount_nn _ _) (Nat.cast_nonneg _)),?_⟩
  intro a ha
  have hp' : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  let ε := √(a/p)
  have he : 0 < ε := by unfold ε; positivity
  have ht := ((tendsto_add_atTop_nat 1).comp (nat_log_limit hp)).eventually (h ε he)
  filter_upwards [ht,eventually_gt_atTop 0] with n hh hn
  let j := Nat.log p n
  have hu : box A n ⊆ levels A p (j+1) :=
    filter_subset_filter _ (range_mono (Nat.lt_pow_succ_log_self hp n).le)
  have hl : preCount A n < ε*√(p:ℝ)^(j+1) :=
    (Nat.cast_le.mpr (card_le_card hu)).trans_lt hh
  have hh' := pow_lt_pow_left₀ hl (preCount_nn A n) (by decide : 2 ≠ 0)
  rw [mul_pow,root_level,show ε^2=a/p by unfold ε; exact sq_sqrt (by positivity),
    Nat.cast_pow,pow_succ' (p:ℝ),← mul_assoc,div_mul_cancel₀ _ hp'.ne'] at hh'
  rw [div_lt_iff₀ (by positivity : 0 < (n:ℝ))]
  refine ((sumset_upper A n).trans_lt hh').trans_le ?_
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_log_le_self p hn.ne') ha.le

theorem absolute_zero (L : Finset ℕ) (R : ℕ) (hp : 1 < p)
    (h : ((Nat.cast (R := ℝ) ∘ sumRep A) ≪ (fun _ => (1:ℝ))))
    (hs : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
      Step (levels A p) L R (δ*√(p:ℝ)^(j+1)) j) :
    (A+A).upperDensity = 0 := by
  obtain ⟨C,k,hc,hC⟩ := actual_cap h
  apply Tendsto.limsup_eq (small_levels_zero hp ?_)
  intro ε he
  obtain ⟨r,δ,_,hδ,hh⟩ := avoids_window L R (root_rate hp)
    he (fun _ => cap_boxes hc hC _) (le_add_of_nonneg_right (sqrt_nonneg _))
    (levels_bound p hc)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hs δ hδ)
  filter_upwards [eventually_ge_atTop (N+r)] with n hn
  exact hh n (by omega) (fun j hj _ => hN j (by omega))

end Erdos749.Projection
