import Erdos749.MarkedBlock

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Cubic
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Marked

/-! For every old i, translate the exceptional target set back by i.
Cauchy only costs the energy in the current annulus, not the energy of
the entire prefix. This is the reason for selecting cheap scales. -/

variable {a : Coin} {H : Seq} {K P : ℝ} {B x : ℕ}

def kept (a : Coin) (P : ℝ) (B x i : ℕ) :=
  (Ico B (2*x^2)).filter fun j =>
    (i+j)%2 = 1 ∧ i+j ∉ bad a (cutoff P x) (width x)

def targets (a : Coin) (P : ℝ) (B x : ℕ) :=
  (Ico B (width x)).filter fun n =>
    n%2 = 1 ∧ 1 < (tiny a (cutoff P x) n).card

lemma kept_sub (a : Coin) (P : ℝ) (B x i : ℕ) :
    kept a P B x i ⊆ Ico B (width x) := by
  intro j hj
  have := mem_Ico.mp (mem_filter.mp hj).1
  unfold width
  exact mem_Ico.mpr (by omega)

lemma translate {i j : ℕ} (hi : i < B) (_hB : B ≤ x^2) (hj : j ∈ kept a P B x i) :
    i+j ∈ targets a P B x ∧ i ∈ slots (i+j) := by
  obtain ⟨hj,ho,hg⟩ := mem_filter.mp hj
  have hh := mem_Ico.mp hj
  have hc : i+j < width x := by unfold width; omega
  refine ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,hc⟩,ho,?_⟩,(slot _ _).mpr (by omega)⟩
  exact lt_of_not_ge fun h => hg (mem_filter.mpr ⟨mem_range.mpr hc,ho,h⟩)

namespace Block

variable (b : Block a H K P B x)
include b

lemma kept_mass (i : ℕ) : (x:ℝ) ≤ (∑ j ∈ kept a P B x i, a.p j) * (4*P) := by
  let T := (Ico B (2*x^2)).filter fun j => i+j ∈ bad a (cutoff P x) (width x)
  have ht : T ⊆ Ico B (width x) := by
    intro j hj
    have := mem_Ico.mp (mem_filter.mp hj).1
    unfold width
    exact mem_Ico.mpr (by omega)
  have hc : T.card ≤ (bad a (cutoff P x) (width x)).card := by
    rw [← card_image_of_injective T (show Function.Injective (i+·) from fun _ _ h =>
      Nat.add_left_cancel h)]
    exact card_le_card (image_subset_iff.mpr fun _ hj => (mem_filter.mp hj).2)
  have he : budget (part a i) (2*x^2) ≤
      budget a.p B + ((∑ j ∈ T, a.p j) + ∑ j ∈ kept a P B x i, a.p j) := by
    have hh : B ≤ 2*x^2 := by have := b.gap; omega
    rw [budget,← sum_range_add_sum_Ico _ hh,budget]
    refine add_le_add (sum_le_sum fun j _ => ?_) ?_
    · unfold part
      split
      · exact le_rfl
      · exact a.pos _
    unfold T kept
    rw [sum_filter,sum_filter,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    unfold part
    split_ifs <;> first | tauto | linarith only [a.pos j]
  have hp := b.ppos
  have hu : 8*P ≤ P^8 := by
    rw [show (8:ℕ) = 7+1 by rfl,pow_succ]
    exact mul_le_mul_of_nonneg_right ((by linarith only [b.large] : (8:ℝ) ≤ P).trans
      (le_self_pow₀ b.pone (by decide))) hp.le
  have ho : budget a.p B * (8*P) ≤ x :=
    (mul_le_mul_of_nonneg_left hu (sum_nonneg fun _ _ => a.pos _)).trans b.old
  linarith only [b.opp i,b.lost ht hc,ho,mul_le_mul_of_nonneg_right he hp.le]

lemma kept_energy (i : ℕ) :
    1 ≤ (64*P^2)*(∑ j ∈ kept a P B x i, (a.p j)^2) := by
  have hp := b.ppos
  have hx := b.xpos
  have hc : ((kept a P B x i).card:ℝ) ≤ 4*(x:ℝ)^2 := by
    have hs : kept a P B x i ⊆ range (4*x^2) := fun j hj =>
      mem_range.mpr (mem_Ico.mp (kept_sub a P B x i hj)).2
    exact_mod_cast (card_le_card hs).trans_eq (card_range _)
  have hh := (cauchy (kept a P B x i) a.p).trans
    (mul_le_mul_of_nonneg_right hc (sum_nonneg fun _ _ => sq_nonneg _))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hx)
  linarith only [pow_le_pow_left₀ hx.le (b.kept_mass i) 2,
    mul_le_mul_of_nonneg_right hh (sq_nonneg P)]

lemma gain : 1 ≤ 64*P^2*(en (width x) a.p - en B a.p) := by
  rw [en,en,← sum_Ico_eq_sub _ b.sub]
  exact (b.kept_energy 0).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (kept_sub _ _ _ _ _) fun _ _ _ => sq_nonneg _)
    (by positivity))

end Block

end Erdos749.Moment.Marked
