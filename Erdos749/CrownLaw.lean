import Erdos749.CrownBudget
import Erdos749.ApexDelta

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Crown

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


variable {f g : M}

def panels (S : V) := (powersetCard 12 S).filter Mosaic.Safe

lemma panel_iff : D ∈ panels S ↔ D ⊆ S ∧ D.card = 12 ∧ Mosaic.Safe D := by
  rw [panels,mem_filter,mem_powersetCard,and_assoc]

/-- A homogeneous degree-twelve correction specified in inclusion
coordinates. The alternating functional vanishes on all smaller faces. -/
def patch (a : Coin) (S : V) : M →ₗ[ℝ] ℝ :=
  ∑ D ∈ panels S, (wt a D * toll a D) • Apex.diff ∅ D

def law (a : Coin) (R : ℕ) (τ : ℝ) (S : V) : M →ₗ[ℝ] ℝ :=
  Mosaic.E a R S + τ⁻¹ • patch a S

lemma patch_eval (a : Coin) (S : V) (f : M) :
    patch a S f = ∑ D ∈ panels S, wt a D * toll a D * Apex.diff ∅ D f := by
  simp [patch,LinearMap.sum_apply]

lemma law_eval (a : Coin) (R : ℕ) (τ : ℝ) (S : V) (f : M) :
    law a R τ S f = Mosaic.E a R S f + τ⁻¹ * patch a S f := by simp [law]

lemma domain (a : Coin) (h : ∀ F ⊆ S, Mosaic.Safe F → f F = g F) :
    law a R τ S f = law a R τ S g := by
  rw [law_eval,law_eval,Mosaic.restrict a h,patch_eval,patch_eval]
  congr 2
  refine sum_congr rfl fun D hd => ?_
  have hw := panel_iff.mp hd
  rw [Apex.diff_cong (show ∀ F, (∅ : V) ⊆ F → F ⊆ ∅ ∪ D → f F = g F from by
    intro F _ hf
    rw [empty_union] at hf
    exact h F (hf.trans hw.1) (fun n => (rmono hf n).trans (hw.2.2 n)))]

lemma restrict_diff (h : D ⊆ S) (f : M) :
    Apex.diff ∅ D (fun F => f (S ∩ F)) = Apex.diff ∅ D f := by
  apply Apex.diff_cong
  intro F _ hf
  rw [empty_union] at hf
  rw [inter_eq_right.mpr (hf.trans h)]

lemma kill_diff (h : ¬ D ⊆ S) (f : M) :
    Apex.diff ∅ D (fun F => f (S ∩ F)) = 0 := by
  obtain ⟨i,hi,hu⟩ := not_subset.mp h
  apply Apex.diff_flat hi
  intro F _
  have he : S ∩ insert i F = S ∩ F := by
    ext j
    by_cases hj : j = i
    · simp [hj,hu]
    simp [hj]
  rw [he]

/-- One repair works across all horizons, not just for each truncated
matrix separately. The catalogues in the toll have no ambient cutoff. -/
theorem projective (a : Coin) (h : S ⊆ T) (f : M) :
    law a R τ T (fun F => f (S ∩ F)) = law a R τ S f := by
  rw [law_eval,law_eval,Mosaic.projective a h,patch_eval,patch_eval]
  congr 2
  have hh : panels S ⊆ panels T := by
    intro D hd
    exact panel_iff.mpr ⟨(panel_iff.mp hd).1.trans h,(panel_iff.mp hd).2⟩
  rw [← sum_subset hh]
  · exact sum_congr rfl fun D hd => by rw [restrict_diff (panel_iff.mp hd).1]
  intro D hd hg
  rw [kill_diff (show ¬ D ⊆ S from fun e => hg (panel_iff.mpr ⟨e,(panel_iff.mp hd).2⟩)),
    mul_zero]

lemma patch_small (a : Coin) (S : V) (hc : X.card < 12) : patch a S (Marked.test X) = 0 := by
  rw [patch_eval]
  refine sum_eq_zero fun D hd => ?_
  rw [Apex.diff_small (hc.trans_eq (panel_iff.mp hd).2.1.symm),mul_zero]

lemma patch_last (a : Coin) (hs : X ⊆ S) (hc : X.card = 12) :
    patch a S (Marked.test X) = if Mosaic.Safe X then wt a X*toll a X else 0 := by
  have he (D) (hd : D ∈ panels S) (hn : D ≠ X) : Apex.diff ∅ D (Marked.test X) = 0 := by
    apply sum_eq_zero
    intro Y hy
    have hu : ¬ X ⊆ Y := fun h =>
      hn (eq_of_subset_of_card_le (h.trans (mem_powerset.mp hy))
        (by rw [(panel_iff.mp hd).2.1,hc])).symm
    simp [Marked.test,hu]
  rw [patch_eval]
  by_cases hh : Mosaic.Safe X
  · rw [sum_eq_single_of_mem X (panel_iff.mpr ⟨hs,hc,hh⟩),ite_eq_left hh]
    · have hq : Apex.diff ∅ X (Marked.test X) = 1 := by
        change ∑ Z ∈ X.powerset, (-1:ℝ)^Z.card * Marked.test X (∅ ∪ Z) = 1
        rw [sum_eq_single_of_mem X (mem_powerset.mpr (subset_refl _))]
        · norm_num [Marked.test,hc]
        intro Z hz hn
        have hu : ¬ X ⊆ Z := fun h => hn (Subset.antisymm (mem_powerset.mp hz) h)
        simp [Marked.test,hu]
      rw [hq,mul_one]
    exact fun D hd hn => by rw [he D hd hn,mul_zero]
  rw [ite_eq_right hh]
  exact sum_eq_zero fun D hd => by rw [he D hd (fun h => hh (h ▸ (panel_iff.mp hd).2.2)),mul_zero]

end Erdos749.Moment.Crown
