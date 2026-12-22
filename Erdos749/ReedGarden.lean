import Erdos749.ReedSow

/-! Asymmetric growth, then reversal, gives a family of paired supports.
Each 1000 bits on the degree scale earn at least 942 bits on each side. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

variable {B s : Bed} {j k c : ℕ} {L : Finset Twin}

lemma step_twice (hB : Clean B) (hL : ∀ x ∈ L, Layer B j 0 c x)
    (hc : c ≤ 488) (hk : k ≤ 488) :
    ∃ M : Finset Twin, (∀ y ∈ M, Layer B j k c y) ∧
      690^k * mass L ≤ (k.factorial : ℝ) * mass M := by
  induction k with
  | zero => exact ⟨L,hL,by simp⟩
  | succ k ih =>
    obtain ⟨M,hm,hh⟩ := ih (by omega)
    obtain ⟨N,hn,he⟩ := sow_many hB hm (by omega) hc
    refine ⟨N,hn,?_⟩
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ']
    calc
      _ = 690 * (690^k * mass L) := by ring
      _ ≤ 690 * (↑k.factorial * mass M) := by gcongr
      _ = ↑k.factorial * (690 * mass M) := by ring
      _ ≤ ↑k.factorial * ((↑k + 1) * mass N) := by gcongr
      _ = _ := by ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem round_price : (2:ℕ)^942 * Nat.factorial 488 ≤ 690^488 := by
  decide +kernel

theorem whole (hB : Clean B) (hL : ∀ x ∈ L, Layer B j 0 c x)
    (hc : c ≤ 488) :
    ∃ M : Finset Twin, (∀ y ∈ M, Layer B j 488 c y) ∧
      2^942 * mass L ≤ mass M := by
  obtain ⟨M,hm,hh⟩ := step_twice hB hL hc le_rfl
  have hp := Nat.cast_le (α:=ℝ) |>.mpr round_price
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat] at hp
  have hg : (0 : ℝ) < ↑(Nat.factorial 488) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  refine ⟨M,hm,le_of_mul_le_mul_left ?_ hg⟩
  rw [← mul_assoc,mul_comm (↑(Nat.factorial 488) : ℝ)]
  exact (mul_le_mul_of_nonneg_right hp (mass_pos L)).trans hh

lemma mass_swap (L : Finset Twin) : mass (L.image Prod.swap) = mass L := by
  unfold mass
  rw [sum_image Prod.swap_injective.injOn]
  exact sum_congr rfl fun x _ => by simp [worth,add_comm]

lemma layer_swap (hL : ∀ x ∈ L, Layer B j k c x) :
    ∀ x ∈ L.image Prod.swap, Layer B j c k x := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact (hL _ hy).swap

theorem garden (hB : Clean B) (j : ℕ) :
    ∃ L : Finset Twin, (∀ x ∈ L, Layer B j 0 0 x) ∧ 2^(1884*j) ≤ mass L := by
  induction j with
  | zero =>
    refine ⟨{(∅,∅)},?_,by simp [mass,worth,weight]⟩
    intro x hx
    rw [mem_singleton.mp hx]
    exact ⟨Row.zero B,Row.zero B,by simp [Opposite]⟩
  | succ j ih =>
    obtain ⟨L,hl,hh⟩ := ih
    obtain ⟨M,hm,he⟩ := whole hB hl (by decide)
    obtain ⟨N,hn,hf⟩ := whole hB (layer_swap hm) le_rfl
    rw [mass_swap] at hf
    refine ⟨N,fun x hx => (hn x hx).advance,?_⟩
    rw [show 1884*(j+1) = 942+(942+1884*j) by omega,pow_add,pow_add]
    exact (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hh (by positivity)).trans he) (by positivity)).trans hf

theorem Row.total (h : Row B j 0 s) : weight s ≤ 488*j*cutoff j := by
  have hg : ∀ p ∈ s, p.natDegree ≤ cutoff j := by
    intro p hp
    by_contra! hh
    exact notMem_empty p ((card_eq_zero.mp h.active) ▸
      (show p ∈ localPart j s from mem_filter.mpr ⟨hp,hh.le⟩))
  exact (sum_le_card_nsmul s natDegree (cutoff j) hg).trans
    (by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ h.count)

end Erdos749.Reed
