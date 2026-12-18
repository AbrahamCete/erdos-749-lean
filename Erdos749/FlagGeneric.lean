import Erdos749.FlagUniversal

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Flag

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {p q t L : ℕ} {V : Finset ℕ}

/-! The density and mixed-cap assumptions are applied only after
the countable intersection. The same exceptional set works for all B. -/

def tests (D : Set ℕ) := ∀ k m, ∃ᶠ L in atTop, test D k m L

theorem generic_tests (hc : 4 ≤ c) :
    ∀ᶠ x in _root_.residual (Space c), tests (sequence x) := by
  apply eventually_countable_forall.mpr
  intro k
  apply eventually_countable_forall.mpr
  intro m
  let P (j : ℕ) (F : Finset ℕ) := ∃ L ≥ j, test F k m L
  have hp (j : ℕ) : extendible c (P j) := by
    intro N F hf h
    let L := j+N+2
    have hu : N ≤ L := by unfold L; omega
    obtain ⟨G,_,he,hg,ht⟩ := frozen k m (by unfold L; omega : 1 < L)
      (hf.trans (range_mono hu)) hc h
    have hm : F ⊆ G := he ▸ inter_subset_left
    refine ⟨G,freeze_eq hf hm ?_,hg,L,by unfold L; omega,ht⟩
    intro x hx hh
    rw [← he]
    exact mem_inter.mpr ⟨hx,mem_range.mpr (hh.trans_le hu)⟩
  refine (generic hp).mono ?_
  intro x hx
  apply frequently_atTop.mpr
  intro j
  obtain ⟨F,⟨L,hl,hh⟩,hf⟩ := hx j
  exact ⟨L,hl,hh.mono hf⟩

lemma critical (k : ℕ) (hb : 0 < (B+B).lowerDensity) :
    ∀ᶠ L in atTop, minimum k k L < (box B (height k k L)).card := by
  let δ := (B+B).lowerDensity / 2
  have hd : 0 < δ := half_pos hb
  have ha : Tendsto (height k k) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun L => by
      change L ≤ _
      have := tall k k L
      omega) tendsto_id
  have hc := ha.eventually (density_margin (half_lt_self hb))
  filter_upwards [hc,eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop ((3^k)^2/δ)]
    with L hc hl hu
  have hh : root L * (minimum k k L)^2 ≤ (3^k)^2 * height k k L := by
    unfold minimum height
    rw [mul_pow,mul_left_comm,← pow_mul (root L),← pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by unfold root; omega)
      (by have := gap k; omega))
  have ht : (L:ℝ) * (minimum k k L:ℝ)^2 ≤ ((3:ℝ)^k)^2 * height k k L := by
    exact_mod_cast (Nat.mul_le_mul_right _ (by unfold root; omega : L ≤ root L)).trans hh
  have he : δ * (height k k L:ℝ) ≤ preCount (B+B) (height k k L) := hc
  by_contra! h
  have hm : preCount B (height k k L) ≤ (minimum k k L:ℝ) := by
    unfold preCount
    exact_mod_cast h
  have hw : 0 < (height k k L:ℝ) := by
    exact Nat.cast_pos.mpr (by have := tall k k L; omega)
  have h₁ := (he.trans ((sumset_upper B (height k k L)).trans
    (pow_le_pow_left₀ (preCount_nn _ _) hm 2)))
  have h₂ : ((3:ℝ)^k)^2 < L*δ := (div_lt_iff₀ hd).mp hu
  have hv := (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (L:ℝ))).trans ht
  exact (not_lt_of_ge hv) (by linarith only [mul_lt_mul_of_pos_right h₂ hw])

end Erdos749.Trap.Flag
