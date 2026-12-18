import Erdos749.Normalization
import Erdos749.Threshold

open Finset Real Filter
open scoped Pointwise Classical
noncomputable section
namespace Erdos749.Width

/-!
Multiscale obstruction for arbitrary (including signed) low-rank digit
constructions. The split rank is an ordinary real matrix rank.
-/

theorem rank_budget {F : Finset ℕ} {P : ℕ → Finset ℕ} {m : ℕ} {C : ℝ}
    (hF : F ⊆ range (4^m)) (hP : ∀ i ∈ range (m+1), P i ⊆ F) (hC : BoundedRep F C) :
    ∑ i ∈ range (m+1), ((P i).card:ℝ)^3 / cutRank (P i) i ≤
      6 * (2:ℝ)^m * (C * (F.card:ℝ)^2) :=
  width_budget hF hP hC (fun i _ => effective_le_rank (P i) i)

theorem rank_obstruction {F : Finset ℕ} {m : ℕ} {C W : ℝ}
    (hF : F ⊆ range (4^m)) (hC : BoundedRep F C) (hW : 0 < W)
    (hw : ∀ i ≤ m, (cutRank F i : ℝ) ≤ W) :
    ((m:ℝ)+1) * (F.card:ℝ) ≤ 6 * C * W * (2:ℝ)^m :=
  width_lower hF hC hW (fun i hi =>
    (effective_le_rank _ _).trans (hw i (Nat.lt_succ_iff.mp (mem_range.mp hi))))

lemma large_cut {F : Finset ℕ} {m : ℕ} {C d : ℝ}
    (hF : F ⊆ range (4^m)) (hC : BoundedRep F C) (hd : 0 < d)
    (hs : d * (2:ℝ)^m ≤ (F.card:ℝ)) :
    ∃ i ≤ m, ((m:ℝ)+1) * d ≤ 6 * C * effective F i := by
  let W := (range (m+1)).sup' (by simp) (effective F)
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' (show (range (m+1)).Nonempty by simp) (effective F)
  change W = effective F i at he
  have hn : F.Nonempty := card_pos.mp (Nat.cast_pos.mp
    (lt_of_lt_of_le (by positivity : 0 < d * (2:ℝ)^m) hs))
  have hw : 0 < W := he.symm ▸ sum_pos (fun _ hx => localWeight_pos i hx) hn
  have he' := width_lower hF hC hw (fun j hj => Finset.le_sup' (effective F) hj)
  refine ⟨i,Nat.lt_succ_iff.mp (mem_range.mp hi),?_⟩
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2 ^ m by positivity)
  rw [← he, mul_assoc ((m:ℝ)+1)]
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans he'

theorem positive_forces_width {A : Set ℕ} {C : ℝ} (hc : GlobalCap A C)
    (hd : 0 < (A+A).lowerDensity) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ m : ℕ in atTop, ∃ i ≤ m,
      ((m:ℝ)+1) * d ≤ 6 * C * effective (box A (4^m)) i := by
  let d := √((A+A).lowerDensity/2) / 2
  have hp : 0 < d := half_pos (sqrt_pos.mpr (half_pos hd))
  have he : d < growth A := lt_of_lt_of_le (half_lt_self (sqrt_pos.mpr (half_pos hd)))
    (growth_of_lower_density hc (half_lt_self hd) (half_pos hd).le)
  refine ⟨d,hp,?_⟩
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 4)).eventually
    (growth_eventual he)
  filter_upwards [ht] with m hm
  apply large_cut (box_range _ _) (hc.box _) hp
  have h : √(↑(4^m : ℕ):ℝ) = 2^m := by
    push_cast
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, mul_comm 2, pow_mul,
      sqrt_sq (by positivity)]
  simpa only [h, preCount] using hm

theorem positive_forces_rank {A : Set ℕ} {C : ℝ} (hc : GlobalCap A C)
    (hd : 0 < (A+A).lowerDensity) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ m : ℕ in atTop, ∃ i ≤ m,
      ((m:ℝ)+1) * d ≤ 6 * C * (cutRank (box A (4^m)) i : ℝ) := by
  obtain ⟨d,hp,ht⟩ := positive_forces_width hc hd
  refine ⟨d,hp,?_⟩
  filter_upwards [ht] with m hm
  obtain ⟨i,hi,he⟩ := hm
  exact ⟨i,hi,he.trans (mul_le_mul_of_nonneg_left (effective_le_rank _ _)
    (mul_nonneg (by norm_num) hc.nn))⟩

/-- Even a different fixed-width nondeterministic description for
each independent split precludes positive lower density. -/
theorem finite_width_zero {A : Set ℕ} {C : ℝ} {W : ℕ} (hc : GlobalCap A C)
    (hw : ∃ᶠ m in atTop, ∀ i ≤ m, HasCover (box A (4^m)) i W) :
    (A+A).lowerDensity = 0 := by
  refine le_antisymm ?_ (lower_nn _)
  by_contra! h
  obtain ⟨d,hp,ht⟩ := positive_forces_width hc h
  have hh := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (6*C*W/d)
  obtain ⟨m,hm,hu,hv⟩ := (hw.and_eventually (ht.and hh)).exists
  obtain ⟨i,hi,he⟩ := hu
  have hb := mul_le_mul_of_nonneg_left (cover_bounds_effective (hm i hi))
    (mul_nonneg (show (0:ℝ) ≤ 6 by norm_num) hc.nn)
  linarith only [he, hb, (div_lt_iff₀ hp).mp hv, hp]

end Erdos749.Width
