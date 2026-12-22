import Erdos749.EstuaryStrip

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Estuary
open Trellis Harbor Splice Narrows
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

def wind (σ : Table n) (X : Bodies n) (i : ↥(sites n)) :=
  if Guard n i.val then σ (address n X.1 X.2) i else 0

def readout (σ : Table n) (X : Bodies n) : Credits n :=
  fun i => localWord n X.1 X.2 i.val - jump (wind σ X i)

variable {σ : Table n} {X Y : Bodies n}

lemma wind_low (hn : Mature n) (σ : Table n) (X : Bodies n) (i : ↥(sites n))
    (hl : i.val < cove n) : jump (wind σ X i) = 0 := by
  rw [wind,ite_eq_right (no_guard hn hl),jump_zero]

lemma readout_low (hn : Mature n) (σ : Table n) (X : Bodies n) (i : ↥(sites n))
    (hl : i.val < cove n) :
    readout σ X i = localWord n X.1 X.2 i.val := by
  rw [readout,wind_low hn _ _ _ hl,sub_zero]

lemma lower_eq (hn : Mature n)
    (he : ∀ i : ↥(sites n), i.val < cove n →
      localWord n X.1 X.2 i.val = localWord n Y.1 Y.2 i.val) :
    address n X.1 X.2 = address n Y.1 Y.2 := by
  unfold address
  apply Prod.ext
  · apply chase_all hn (Segment.initial hn)
    intro i hi _ hu _
    have hh := he ⟨i,hi⟩ (hu.trans_le ((place_tip n).trans hn.tip_end))
    simpa only [localWord,ite_eq_left hu] using hh
  apply chase hn (Segment.lower hn)
  intro i hi hl hu _
  have hh := he ⟨i,hi⟩ hu
  simpa only [localWord,ite_eq_right ((place_tip n).trans hl).not_gt] using hh

lemma same_wind (hn : Mature n) (hu : readout σ X = readout σ Y) :
    wind σ X = wind σ Y := by
  have he : address n X.1 X.2 = address n Y.1 Y.2 := by
    apply lower_eq hn
    intro i hi
    rw [← readout_low hn σ X i hi,← readout_low hn σ Y i hi,hu]
  funext i
  rw [wind,wind,he]

lemma read_inj (hn : Mature n) (σ : Table n) : Function.Injective (readout σ) := by
  intro X Y hh
  have he (i : ℕ) (hi : i ∈ sites n) :
      localWord n X.1 X.2 i = localWord n Y.1 Y.2 i := by
    have hu := congrFun hh ⟨i,hi⟩
    simp only [readout,same_wind hn hh,sub_left_inj] at hu
    exact hu
  apply Prod.ext
  · apply chase_all hn (Segment.initial hn)
    intro i hi _ hu _
    simpa only [localWord,ite_eq_left hu] using he i hi
  apply chase_all hn (Segment.after hn)
  intro i hi hl _ _
  simpa only [localWord,ite_eq_right ((place_tip n).trans hl).not_gt] using he i hi

lemma footprint_eq (hn : Mature n) : footprint n = space n := by
  refine le_antisymm (inside hn) ?_
  have h := Fintype.card_le_of_injective (readout (n:=n) (fun _ _ => 0))
    (read_inj hn _)
  rw [bodies_card,credits_card] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 4)).mp h

/-- The mask removes the front entirely. Addressed translations operate
triangularly on the remaining product, so the readout is a permutation. -/
def decode (hn : Mature n) (σ : Table n) : Bodies n ≃ Credits n :=
  Equiv.ofBijective (readout σ) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨read_inj hn σ,by rw [bodies_card,credits_card,footprint_eq hn]⟩)

lemma stock_eq (hn : Mature n) (c : Bool) :
    quota n * (stock n c).card = 2^space n := by
  rw [stock_value hn,prod_pow_eq_pow_sum,←footprint_eq hn,footprint]
  congr 1
  exact sum_attach _ _

lemma pitch_used (hn : Mature n) : n ≤ ((sites n).card+2^25)*pitch n := by
  have hh : footprint n ≤ (sites n).card*pitch n := by
    simpa only [footprint,smul_eq_mul] using sum_le_card_nsmul (sites n) (grain n) (pitch n)
      (fun i hi => Nat.le_of_dvd (pitch_pos _) (grain_dvd hn
        ((Nat.le_add_right ..).trans ((mem_sites.mp hi).right hn))))
  rw [footprint_eq hn] at hh
  rw [add_mul]
  exact (space_front hn).symm.le.trans (Nat.add_le_add hh hn.dw_max)

lemma quota_high : Tendsto quota atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [mature,band_high.eventually (eventually_ge_atTop (k+2^25))] with n hn hb
  have ht := (pitch_mul hn.first).le.trans ((epoch_le hn.positive).trans (pitch_used hn))
  rw [mul_comm (pitch n)] at ht
  have h := Nat.le_of_mul_le_mul_right ht (pitch_pos _)
  have he : band n+24 < 2^(band n+24) := Nat.lt_two_pow_self
  have hh : k ≤ (sites n).card := by omega
  have hm : (sites n).card ≤ mass n := Nat.le_mul_of_pos_right _ (by decide : 0 < tax)
  exact (hh.trans hm).trans Nat.lt_two_pow_self.le

end Erdos749.Estuary
