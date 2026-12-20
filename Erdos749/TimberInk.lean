import Erdos749.TimberRun
import Erdos749.TimberReserve

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Timber
open Trellis Harbor Splice

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}

def ink (n : ℕ) := (epoch n + 1)^10
def colors (i : ℕ) := (2*(epoch (wall i)+1))^10
def tax (n : ℕ) := 64*(band n+64)
def radius (n : ℕ) := (epoch n+1)^4

lemma ink_pos (n : ℕ) : 0 < ink n := by unfold ink; positivity
lemma colors_pos (i : ℕ) : 0 < colors i := by unfold colors; positivity

lemma room_coarse (j : ℕ) : room (j+1) ≤ 2^(3*(j+65)) := by
  rw [room,show j+1+64=j+65 by omega,show 3*(j+65)=j+65+(j+65)*2 by omega,
    pow_add 2 (j+65) ((j+65)*2), pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2)

lemma height (n : ℕ) : epoch n + 1 ≤ 2^(3*(band n+65)) :=
  (show epoch n + 1 ≤ room (band n+1) from tier_lt _).trans (room_coarse _)

lemma color_price (hn : wall i ≤ n) : 16*colors i ≤ 2^tax n := by
  have he := (Nat.add_le_add_right (epoch_mono hn) 1).trans (height n)
  have hc : 2*(epoch (wall i)+1) ≤ 2^(3*(band n+65)+1) := by
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_right _ he
  refine (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hc 10)).trans ?_
  rw [← pow_mul,show 16 = 2^4 by decide, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold tax; omega)

lemma Mature.colors (h : Mature n) (hi : i ∈ inside n) :
    ink n ≤ Timber.colors i := by
  have hh := h.old_epoch (in_wall hi).1
  have := h.slow
  apply Nat.pow_le_pow_left
  unfold power at hh
  omega

lemma Mature.budget (h : Mature n) :
    (band n+25)*2^(band n+25)*tax n ≤ bits n := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 1024)).mpr
  apply le_trans _ (tier_fits h.first)
  change _ ≤ 2^(band n+64)*(band n+64)^2
  rw [tax,show band n+64 = band n+25+39 by omega,pow_add _ _ 39]
  have hh : band n + 25 ≤ band n + 25 + 39 := by omega
  calc
    _ ≤ (band n+25+39)*2^(band n+25)*(64*(band n+25+39))*1024 := by gcongr
    _ = 2^(band n+25) * (64*1024) * (band n+25+39)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by decide))

lemma Mature.tax_bound (h : Mature n) : tax n ≤ bits n := by
  have hh := h.budget
  exact (Nat.le_mul_of_pos_left _ (by positivity)).trans hh

lemma Mature.inside_budget (h : Mature n) : (inside n).card*tax n ≤ bits n :=
  (Nat.mul_le_mul_right _ h.length).trans h.budget

lemma Mature.inside_size (h : Mature n) : (inside n).card ≤ bits n :=
  (Nat.le_mul_of_pos_right _ (by unfold tax; positivity)).trans h.inside_budget

lemma Mature.resident (h : Mature n) (hi : i ∈ inside n) :
    purse n ≤ pitch (wall i) := by
  obtain ⟨hl,hu⟩ := in_wall hi
  have hh := h.old_epoch hl
  have := h.slow
  have := band_mono hu
  apply Nat.pow_le_pow_right (by decide)
  unfold power at hh ⊢
  unfold bits
  omega

lemma Mature.slab_funds (h : Mature n) (hi : i ∈ inside n) :
    16*Timber.colors i ≤ 2^pitch (wall i) :=
  (color_price (in_wall hi).2).trans
    ((Nat.pow_le_pow_right (by decide) h.tax_bound).trans
      ((h.resident hi).trans Nat.lt_two_pow_self.le))

end Erdos749.Timber
