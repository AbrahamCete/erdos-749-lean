import Erdos749.SoundScreen

/-! A folded high digit. Its actual integer lift only visits a small
list of residues modulo the full place, including the carry corrections. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators

variable {m h z b u k C a : ℕ} {U : Finset ℕ}

def turn (m z b : ℕ) := (z+(m-b))%m

lemma turn_lt (hm : 0 < m) (z b : ℕ) : turn m z b < m := Nat.mod_lt _ hm

lemma turn_eq (hb : b < m) (z : ℕ) : turn m z b + b ≡ z [MOD m] := by
  apply ((Nat.mod_modEq (z+(m-b)) m).add_right b).trans
  rw [add_assoc,Nat.sub_add_cancel hb.le]
  exact Nat.add_mod_right _ _

def smear (h m : ℕ) (u : ℕ × ℕ) : ZMod h :=
  (u.1 : ZMod h) + ↑(m*u.2) - ↑(m*66)

def film (h m : ℕ) (U : Finset ℕ) : Finset (ZMod h) :=
  (U ×ˢ range (h/m+67)).image (smear h m)

def frame (m C : ℕ) (a : ZMod h) (U : Finset ℕ) :=
  (film h m U).image fun t => a - C*t

lemma film_size (hm : m ≤ h) (U : Finset ℕ) :
    #(film h m U) * m ≤ 68 * h * #U := by
  refine (Nat.mul_le_mul_right _ card_image_le).trans ?_
  rw [card_product,card_range,mul_assoc,mul_comm (68*h)]
  apply Nat.mul_le_mul_left
  rw [add_mul]
  have := Nat.div_mul_le_self h m
  omega

lemma frame_size (hm : m ≤ h) (C : ℕ) (a : ZMod h) (U : Finset ℕ) :
    #(frame m C a U) * m ≤ 68 * h * #U :=
  (Nat.mul_le_mul_right _ card_image_le).trans (film_size hm U)

lemma smear_partial (hz : z < h) (hu : u < m) (hb : b < m)
    (he : u+b ≡ z [MOD m]) (hk : k ≤ 64) :
    ∃ r < h/m+67, z + m*66 = u+k*m + (b+m*r) := by
  have ha : u+k*m+b ≤ z + m*66 := by
    have := Nat.mul_le_mul_right m hk
    omega
  have hg : u+k*m+b ≡ z + m*66 [MOD m] := by
    rw [add_right_comm]
    unfold Nat.ModEq
    rw [Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_left]
    exact he
  obtain ⟨r,hr⟩ := (Nat.modEq_iff_dvd' ha).mp hg
  refine ⟨r,?_,by omega⟩
  have hi := Nat.lt_mul_div_succ h (show 0 < m by omega)
  rw [mul_add,mul_one] at hi
  apply lt_of_mul_lt_mul_left (a:=m)
  · rw [mul_add]
    omega
  · omega

lemma film_mem (hz : z < h) (hu : u < m) (hb : b < m)
    (hU : b ∈ U) (he : u+b ≡ z [MOD m]) (hk : k ≤ 64 ∨ m=h) :
    (z:ZMod h) - ↑(u+k*m) ∈ film h m U := by
  rcases hk with hk|rfl
  · obtain ⟨r,hr,hz⟩ := smear_partial hz hu hb he hk
    refine mem_image.mpr ⟨(b,r),mem_product.mpr ⟨hU,mem_range.mpr hr⟩,?_⟩
    have hv := congrArg (Nat.cast : ℕ → ZMod h) hz
    unfold smear
    simp only [Nat.cast_add] at hv ⊢
    linear_combination -hv
  · refine mem_image.mpr ⟨(b,66),mem_product.mpr ⟨hU,mem_range.mpr (show 66 < m/m+67 from Nat.lt_add_left _ (by decide))⟩,?_⟩
    have hv := (ZMod.natCast_eq_natCast_iff ..).mpr he
    simp [smear,Nat.cast_add] at hv ⊢
    linear_combination hv

lemma frame_mem (hz : z < h) (hb : b < m) (hU : b ∈ U) (hk : k ≤ 64 ∨ m=h)
    (C a : ℕ) (v : ZMod h) (hv : v = a + C*(z:ZMod h)) :
    ((a + C * (turn m z b + k*m) : ℕ) : ZMod h) ∈ frame m C v U := by
  have hh := film_mem hz (turn_lt (by omega) z b) hb hU (turn_eq hb z) hk
  refine mem_image.mpr ⟨_,hh,?_⟩
  rw [hv]
  push_cast
  ring

end Erdos749.Sound
