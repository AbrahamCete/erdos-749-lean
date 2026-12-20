import Erdos749.DialMenu

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Dial
open Trellis

open scoped BigOperators
open Function
variable {a b c d e f g i j k l m n p q r s t u v w M T R : ℕ}

def wheel (T : ℕ) := (10^8*T^128)^2

lemma wheel_size (h : 0 < T) : 1024 ≤ wheel T ∧ T ≤ wheel T := by
  have hh : T ≤ T^128 := by
    exact (pow_one T).symm.le.trans (Nat.pow_le_pow_right h (by decide : 1 ≤ 128))
  have hs : 1 ≤ T^128 := Nat.pow_pos h
  have hg : T ≤ 10^8*T^128 := hh.trans (Nat.le_mul_of_pos_left _ (by decide))
  exact ⟨le_trans (by decide : 1024 ≤ (10^8)^2)
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hs) _),
    hg.trans ((pow_one _).symm.le.trans (Nat.pow_le_pow_right (h.trans_le hg) (by decide)))⟩

lemma wheel_room (h : 0 < T) (hp : (wheel T)^49 ≤ p) :
    Layout p (wheel T) (p/(wheel T)^48) T := by
  obtain ⟨hb,hi⟩ := wheel_size h
  have hh : 0 < (wheel T)^48 := Nat.pow_pos (h.trans_le hi)
  have he : wheel T ≤ p/(wheel T)^48 := (Nat.le_div_iff_mul_le hh).mpr
    (by rw [← pow_succ'];exact hp)
  refine ⟨h,le_rfl,hb,hi,he,Nat.mul_div_le ..,?_⟩
  have hh' : 1 ≤ p/(wheel T)^48 := le_trans h (le_trans hi he)
  calc
    p ≤ (wheel T)^48*(p/(wheel T)^48+1) := (Nat.lt_mul_div_succ p hh).le
    _ ≤ (wheel T)^48*(p/(wheel T)^48+p/(wheel T)^48) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left hh' _)
    _ = _ := by ring

lemma working (h : 0 < T) (hw : 4*(wheel T)^49 ≤ 2^w) :
    ∃ p R, p.Prime ∧ Layout p (wheel T) R T ∧ 2*p ≤ 2^w ∧ 2^w ≤ 4*p := by
  have hm := Nat.pow_pos (h.trans_le (wheel_size h).2) (n:=49)
  have hh : 2 ≤ w := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (by norm_num;omega)
  obtain ⟨p,hp,ho,hr⟩ := Nat.exists_prime_lt_and_le_two_mul (2^(w-2)) (by positivity)
  have he : 4*2^(w-2) = 2^w := by
    rw [show 4 = 2^2 by decide, ← pow_add,Nat.add_sub_of_le hh]
  exact ⟨p,_,hp,wheel_room h (by omega),by omega,by omega⟩

/-- A menu of sparse sets for each color. Two sets of one color have sum
multiplicity at most two, and across colors there is no multiplicity.
Taking the union of all sets of any one color gives an exact cyclic basis. -/
structure Album (w T : ℕ) where
  entry : Fin T → Finset (Finset (Word w))
  ways : ∀ c, (entry c).card ≤ (wheel T)^101
  small : ∀ c, ∀ U ∈ entry c, U.card ≤ 2^w
  cap : ∀ c d, ∀ U ∈ entry c, ∀ V ∈ entry d, Bound U V (if c=d then 2 else 1)
  basis : ∀ c, ∀ z : Word w, ∃ U ∈ entry c, ∃ V ∈ entry c, ∃ x ∈ U, ∃ y ∈ V, x+y=z

theorem album (h : 0 < T) (hw : 4*(wheel T)^49 ≤ 2^w) : Nonempty (Album w T) := by
  obtain ⟨p,R,hp,hl,ha,hb⟩ := working h hw
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨f,hf⟩ := hl.mask
  obtain ⟨ν,hν⟩ := hl.pick
  exact ⟨menu (wheel T) R w f ν,hl.ways w f ν,
    fun _ _ h => menu_small ha h,fun _ _ _ hu _ hv => hl.crosses ha hν hu hv,
    hl.covers hb hf hν⟩

end Erdos749.Dial
