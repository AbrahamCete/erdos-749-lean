import Erdos749.DialArc

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Dial
open Trellis

open scoped BigOperators
open Function
variable {a b c d e f g i j k l m n p q r s t u v w M T R : ℕ}
variable {x y z : ZMod p}

def grid (p R : ℕ) := (range (p/R)).image fun k => ((k*R:ℕ):ZMod p)

def around (R : ℕ) (x : ZMod p) :=
  (grid p R).filter fun y => Short (24*R) (2*(x-y))

lemma mem_around : y ∈ around R x ↔ y ∈ grid p R ∧ Short (24*R) (2*(x-y)) :=
  mem_filter

lemma own (hx : x ∈ grid p R) : x ∈ around R x :=
  mem_around.mpr ⟨hx,by simpa using Short.zero p (24*R)⟩

lemma grid_size (h : Layout p M R T) : (grid p R).card ≤ 2*M^48 :=
  card_image_le.trans ((card_range _).le.trans
    ((Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self p R).trans h.dense) h.rpos)))

lemma grid_cover [NeZero p] (h : Layout p M R T) (x : ZMod p) :
    ∃ a ∈ grid p R, Short (2*R) (x-a) := by
  let k := min (x.val/R) (p/R-1)
  have he := h.wide
  have hp := h.rpos
  have hm := Nat.div_add_mod p R
  have hr := Nat.mod_lt p hp
  have hv := Nat.div_add_mod x.val R
  have hv' := Nat.mod_lt x.val hp
  have hs : 1 ≤ p/R := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hk : k < p/R := by unfold k;omega
  have hl : k*R ≤ x.val := Nat.le_trans
    (Nat.mul_le_mul_right _ (min_le_left ..)) (Nat.div_mul_le_self ..)
  have hu : x.val - k*R ≤ 2*R := by
    rcases min_choice (x.val/R) (p/R-1) with hi|hi
    · change k = _ at hi
      rw [hi,mul_comm]
      omega
    · change k = _ at hi
      rw [hi,Nat.sub_mul,one_mul,mul_comm (p/R)]
      have := x.val_lt
      omega
  refine ⟨_,mem_image.mpr ⟨k,mem_range.mpr hk,rfl⟩,?_⟩
  have hq := Short.nat p hu
  rwa [Nat.cast_sub hl,ZMod.natCast_zmod_val] at hq

lemma Layout.nonzero [Fact p.Prime] (h : Layout p M R T) (ha : 0 < a) (hu : a ≤ M) :
    (a:ZMod p) ≠ 0 :=
  fun hx => (Nat.not_dvd_of_pos_of_lt ha (hu.trans_lt h.lt))
    ((ZMod.natCast_eq_zero_iff ..).mp hx)

lemma Layout.two [Fact p.Prime] (h : Layout p M R T) : (2:ZMod p) ≠ 0 := by
  simpa using h.nonzero (a:=2) (by decide) (by have := h.base;omega)

lemma grid_lift (ha : a < p/R) (hj : j < R) : a*R+j < p := by
  exact lt_of_lt_of_le (by rw [Nat.succ_mul];omega : a*R+j < (a+1)*R)
    ((Nat.mul_le_mul_right _ ha).trans (Nat.div_mul_le_self ..))

lemma grid_unique (hx : x ∈ grid p R) (hy : y ∈ grid p R) (hi : i < R) (hj : j < R)
    (he : x+i = y+j) : x = y ∧ i = j := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  rw [← Nat.cast_add,← Nat.cast_add] at he
  have hv := ((ZMod.natCast_eq_natCast_iff ..).mp he).eq_of_lt_of_lt
    (grid_lift (mem_range.mp ha) hi) (grid_lift (mem_range.mp hb) hj)
  have hh : a = b := by
    rcases lt_trichotomy a b with h|h|h
    · have ht := Nat.mul_le_mul_right R h
      rw [Nat.succ_mul] at ht
      omega
    · exact h
    · have ht := Nat.mul_le_mul_right R h
      rw [Nat.succ_mul] at ht
      omega
  subst b
  exact ⟨rfl,by omega⟩

lemma around_size [Fact p.Prime] (h : Layout p M R T) (x : ZMod p) :
    (around R x).card ≤ 64 := by
  let f (z : ZMod p × ℕ) := 2*(x-(z.1+(z.2:ZMod p)))
  have hh : (around R x ×ˢ range R).card ≤
      (univ.filter (Short (26*R) : ZMod p → Prop)).card := by
    apply card_le_card_of_injOn f
    · rintro ⟨y,i⟩ hz
      obtain ⟨hy,hi⟩ := mem_product.mp hz
      have he := (mem_around.mp hy).2.sub ((Short.nat p (mem_range.mp hi).le).twice)
      exact mem_filter.mpr ⟨mem_univ _,by
        change Short (26*R) (2*(x-(y+(i:ZMod p))))
        rw [show (2*(x-(y+(i:ZMod p))):ZMod p) = 2*(x-y)-2*(i:ZMod p) by ring]
        exact he.mono (by omega)⟩
    · rintro ⟨y,i⟩ hy ⟨z,j⟩ hz he
      obtain ⟨hy,hi⟩ := mem_product.mp hy
      obtain ⟨hz,hj⟩ := mem_product.mp hz
      have hu := grid_unique (mem_around.mp hy).1 (mem_around.mp hz).1
        (mem_range.mp hi) (mem_range.mp hj) (sub_right_injective (mul_left_cancel₀ h.two he))
      exact Prod.ext hu.1 hu.2
  rw [card_product,card_range] at hh
  apply Nat.le_of_mul_le_mul_right _ h.rpos
  exact hh.trans ((Short.count ..).trans (by have := h.rpos;omega))

end Erdos749.Dial
