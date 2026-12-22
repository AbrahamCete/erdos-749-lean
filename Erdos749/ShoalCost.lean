import Erdos749.ShoalFleet

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Shoal
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

def poles (a b : ℕ) := Ico (slot a) (slot b)
def inside (n : ℕ) := poles (lane n).a (lane n).b

lemma mem_poles (ha : Edge a) :
    i ∈ poles a b ↔ a ≤ wall i ∧ wall (i+1) ≤ b := by
  rw [poles,mem_Ico]
  constructor
  · intro h
    exact ⟨le_trans ha.ge (wall_mono.monotone h.1),
      (wall_mono.monotone h.2).trans (wall_le b)⟩
  rintro ⟨h,g⟩
  exact ⟨wall_mono.le_iff_le.mp ((wall_le _).trans h), slot_ge g⟩

lemma mem_inside : i ∈ inside n ↔ (lane n).a ≤ wall i ∧ wall (i+1) ≤ (lane n).b :=
  mem_poles (low_edge _)

lemma in_wall (h : i ∈ inside n) :
    (lane n).a ≤ wall i ∧ wall i ≤ n :=
  ⟨(mem_inside.mp h).1,(wall_mono.monotone (Nat.le_succ i)).trans
    ((mem_inside.mp h).2.trans (lane n).right)⟩

lemma interior (h : (lane n).a ≤ a) (g : b ≤ (lane n).b) :
    poles a b ⊆ inside n := by
  intro i hi
  exact mem_Ico.mpr ⟨(slot_mono h).trans (mem_Ico.mp hi).1,
    (mem_Ico.mp hi).2.trans_le (slot_mono g)⟩

def slabAddress (i : ℕ) := (epoch (wall i),wall i / pitch (wall i))

lemma address_injective : Function.Injective slabAddress := by
  intro i j h
  obtain ⟨he,hd⟩ := Prod.mk.inj h
  have hh := same_pitch he
  have hu := Nat.div_mul_cancel (align i)
  have hv := Nat.div_mul_cancel (align j)
  exact wall_mono.injective (hu.symm.trans ((congrArg₂ Nat.mul hd hh).trans hv))

lemma Mature.address (h : Mature n) (hi : i ∈ inside n) :
    slabAddress i ∈ Icc (power n) (epoch n) ×ˢ range (2^(band n+25)) := by
  obtain ⟨ha,hb⟩ := in_wall hi
  refine mem_product.mpr ⟨mem_Icc.mpr ⟨h.old_epoch ha,epoch_mono hb⟩,mem_range.mpr ?_⟩
  change wall i / pitch (wall i) < _
  rw [Nat.div_lt_iff_lt_mul (pitch_pos _),mul_comm]
  exact (pitch_lower _).trans_le (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (band_mono hb) _)))

lemma Mature.length (h : Mature n) : (inside n).card ≤ (band n+25)*2^(band n+25) := by
  apply (card_le_card_of_injOn slabAddress (fun _ hi => h.address hi) address_injective.injOn).trans
  rw [card_product,Nat.card_Icc,card_range]
  exact Nat.mul_le_mul_right _ (by unfold power; omega)

/-- A fixed-color menu, no factor growing with the epoch. -/
def feeBits : ℕ := 65536

lemma cost_limit (h : Mature n) :
    (band n+25)*2^(band n+25)*feeBits ≤ bits n := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 1024)).mpr
  apply le_trans _ (tier_fits h.first)
  change _ ≤ 2^(band n+64)*(band n+64)
  rw [show band n+64 = band n+25+39 by omega,pow_add _ _ 39]
  calc
    _ = 2^(band n+25) * (feeBits*1024) * (band n+25) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by decide)) (by omega)

lemma pay (h : Mature n) : (inside n).card*feeBits ≤ bits n :=
  (Nat.mul_le_mul_right _ h.length).trans (cost_limit h)

set_option exponentiation.threshold 65536 in
lemma cost : (Dial.wheel 2)^101 ≤ 2^feeBits := by
  have hh := Nat.mul_le_mul_right (2^128) (by decide : 10^8 ≤ 2^27)
  apply (Nat.pow_le_pow_left (Nat.pow_le_pow_left hh 2) 101).trans
  rw [← pow_add,← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by decide)

lemma clash_price (h : Mature n) : 2^(inside n).card ≤ purse n := by
  exact Nat.pow_le_pow_right (by decide) ((Nat.le_mul_of_pos_right _ (by decide : 0<feeBits)).trans (pay h))

lemma fits (h : Mature n) (hi : i ∈ inside n) :
    feeBits ≤ pitch (wall i) := by
  have ht : feeBits ≤ bits n := (Nat.le_mul_of_pos_left feeBits
    (Nat.mul_pos (Nat.succ_pos (band n+24)) (Nat.pow_pos (by decide : 0 < 2) (n:=band n+25)))).trans
      (cost_limit h)
  have he := h.old_epoch (in_wall hi).1
  have hb := band_mono (in_wall hi).2
  have hs := h.slow
  apply ht.trans
  apply Nat.lt_two_pow_self.le.trans
  exact Nat.pow_le_pow_right (by decide) (by unfold bits power at *; omega)

end Erdos749.Shoal
