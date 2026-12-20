import Erdos749.TimberGeometry

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Timber
open Trellis Harbor Splice

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}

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

lemma address_injective : Injective slabAddress := by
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

end Erdos749.Timber
