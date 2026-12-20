import Erdos749.DialAlbum
import Erdos749.TimberOffice

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Page
open Trellis Harbor Splice Timber

open scoped BigOperators
open Function
variable {a b c d e f g i j k l m n p q r s t u v w x y z L Q C : ℕ}


def expense (n : ℕ) := 32768 * tax n

lemma full_budget (h : Mature n) :
    (band n+25)*2^(band n+25)*expense n ≤ bits n := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 1024)).mpr
  apply le_trans _ (tier_fits h.first)
  change _ ≤ 2^(band n+64)*(band n+64)^2
  rw [expense,tax,show band n+64 = band n+25+39 by omega,pow_add _ _ 39]
  have hh : band n + 25 ≤ band n + 25 + 39 := by omega
  calc
    _ ≤ (band n+25+39)*2^(band n+25)*(32768*(64*(band n+25+39)))*1024 := by gcongr
    _ = 2^(band n+25) * (32768*64*1024) * (band n+25+39)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by decide))

lemma pay (h : Mature n) : (inside n).card*expense n ≤ bits n :=
  (Nat.mul_le_mul_right _ h.length).trans (full_budget h)

lemma cost (hi : wall i ≤ n) : (Dial.wheel (colors i))^101 ≤ 2^expense n := by
  have hc : colors i ≤ 2^tax n :=
    (Nat.le_mul_of_pos_left _ (by decide : 0<16)).trans (color_price hi)
  have he : 10^8 ≤ 2^tax n :=
    (by decide : 10^8 ≤ 2^27).trans (Nat.pow_le_pow_right (by decide) (by unfold tax;omega))
  have hh := Nat.mul_le_mul he (Nat.pow_le_pow_left hc 128)
  apply (Nat.pow_le_pow_left (Nat.pow_le_pow_left hh 2) 101).trans
  rw [← pow_mul 2 (tax n) 128,← pow_add,← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold expense;omega)

def Open (i : ℕ) := 4*(Dial.wheel (colors i))^49 ≤ 2^span i

lemma opened (h : Mature n) (hi : i ∈ inside n) : Open i := by
  have hh := (Dial.wheel_size (colors_pos i)).1
  have hm : 4 ≤ (Dial.wheel (colors i))^52 :=
    le_trans (by omega : 4 ≤ Dial.wheel (colors i))
      ((pow_one _).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have ht : expense n ≤ bits n := (Nat.le_mul_of_pos_left (expense n)
    (Nat.mul_pos (Nat.succ_pos (band n+24)) (Nat.pow_pos (by decide : 0 < 2) (n:=band n+25)))).trans (full_budget h)
  have hw : expense n ≤ span i := by
    rw [span_eq]
    exact ht.trans (Nat.lt_two_pow_self.le.trans (h.resident hi))
  unfold Open
  exact (Nat.mul_le_mul_right _ hm).trans ((pow_add _ 52 49).symm.le.trans
    ((cost (in_wall hi).2).trans (Nat.pow_le_pow_right (by decide) hw)))

def shelf (i : ℕ) (hi : Open i) := Classical.choice (Dial.album (colors_pos i) hi)

def guide (n i : ℕ) : Finset (Finset (Word (span i))) :=
  if hi : Open i then (shelf i hi).entry
    ⟨book.tag n i % colors i,Nat.mod_lt _ (colors_pos i)⟩ else {∅}

lemma guide_eq (h : Mature n) (hi : i ∈ inside n) : guide n i =
    (shelf i (opened h hi)).entry ⟨book.tag n i, label_lt h hi⟩ := by
  simp only [guide,dite_eq_left (opened h hi),Nat.mod_eq_of_lt (label_lt h hi)]

lemma guide_exists (n i : ℕ) : (guide n i).Nonempty := by
  unfold guide
  split
  · rename_i h
    obtain ⟨_,hu,_⟩ := (shelf i h).basis
      ⟨book.tag n i % colors i,Nat.mod_lt _ (colors_pos i)⟩ 0
    exact ⟨_,hu⟩
  exact singleton_nonempty _

lemma guide_cap (h : Mature n) (g : Mature l) (hi : i ∈ inside n) (hj : i ∈ inside l)
    {U V : Finset (Word (span i))} (hu : U ∈ guide n i) (hv : V ∈ guide l i) :
    Bound U V (if book.tag n i=book.tag l i then 2 else 1) := by
  rw [guide_eq h hi] at hu
  rw [guide_eq g hj] at hv
  simpa only [Fin.mk.injEq] using (shelf i (opened h hi)).cap _ _ _ hu _ hv

end Erdos749.Page
