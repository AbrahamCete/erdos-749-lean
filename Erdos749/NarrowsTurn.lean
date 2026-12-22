import Erdos749.NarrowsWalk

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Narrows
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

abbrev Turn (w : ℕ) := Fin (2^(w / 2^32))

def jump {w : ℕ} (a : Turn w) : Word w :=
  join w (0:Word (w/2)) (a.val:Word (w/2))

lemma jump_eq {w : ℕ} (a : Turn w) :
    jump a = ((4^(w/2)*a.val : ℕ) : Word w) := by
  have hh : a.val < 4^(w/2) := by
    refine a.isLt.trans_le ?_
    rw [show 4=2^2 by rfl,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by norm_num;omega)
  simp [jump,Splice.join,ZMod.val_natCast,Nat.mod_eq_of_lt hh]

lemma jump_zero (w : ℕ) : jump (0 : Turn w) = 0 := by
  rw [jump_eq];simp

lemma jump_inj {w : ℕ} : Function.Injective (@jump w) := by
  intro a b h
  have hh (b : Turn w) : 4^(w/2)*b.val < 4^w := by
    have hu : 2^(w/2^32) ≤ 4^(w-w/2) := by
      rw [show 4=2^2 by rfl,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by norm_num;omega)
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (b.isLt.trans_le hu) (by positivity))
    rw [← pow_add,Nat.add_sub_of_le (by omega)]
  rw [jump_eq,jump_eq,ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (hh a),Nat.mod_eq_of_lt (hh b)] at h
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by positivity) h)

variable {U V : Finset (Word w)} {a b : Turn w} {X : Word w}

def shift (U : Finset (Word w)) (a : Turn w) := U.image (· + jump a)

lemma shift_mem : X ∈ shift U a ↔ X - jump a ∈ U := by
  rw [shift,mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rwa [add_sub_cancel_right]
  exact fun h => ⟨_,h,sub_add_cancel ..⟩

lemma shift_zero (U : Finset (Word w)) : shift U 0 = U := by simp [shift,jump_zero]

lemma shift_small (U : Finset (Word w)) (a : Turn w) : (shift U a).card ≤ U.card := card_image_le

lemma shift_cap (h : Bound U V C) (a b : Turn w) : Bound (shift U a) (shift V b) C := by
  intro Z
  apply le_trans _ (h (Z-jump a-jump b))
  apply card_le_card_of_injOn (· - jump a)
  · intro x hx
    obtain ⟨hu,hv⟩ := mem_meet.mp hx
    apply mem_meet.mpr
    rw [show Z-jump a-jump b-(x-jump a)=Z-x-jump b by abel]
    exact ⟨shift_mem.mp hu,shift_mem.mp hv⟩
  exact fun _ _ _ _ he => sub_left_inj.mp he

lemma jump_lo (h : d+d=w) (a : Turn w) : bot d (jump a) = 0 := by
  have hd : w/2=d := by omega
  unfold jump
  rw [hd,bot_join h]

lemma shift_open (h : Shoal.Aperture U) (a : Turn w) : Shoal.Aperture (shift U a) := by
  constructor
  · intro d hd z
    apply le_trans _ (h.low d hd z)
    apply card_le_card_of_injOn (· - jump a)
    · intro x hx
      obtain ⟨hu,he⟩ := mem_cell.mp hx
      exact mem_cell.mpr ⟨shift_mem.mp hu,by rw [bot_sub (by omega),jump_lo hd,sub_zero,he]⟩
    exact fun _ _ _ _ he => sub_left_inj.mp he
  intro d hd z
  apply le_trans _ (h.high d hd (z-top d d (jump a)))
  apply card_le_card_of_injOn (· - jump a)
  · intro x hx
    obtain ⟨hu,he⟩ := mem_cell.mp hx
    refine mem_cell.mpr ⟨shift_mem.mp hu,eq_sub_iff_add_eq.mpr ?_⟩
    have hh := top_sum hd.le (x-jump a) (jump a)
    rw [sub_add_cancel,he,jump_lo hd] at hh
    have hp : ∀ t : Word d, pass t 0 = 0 := by
      intro t
      simp only [pass,ZMod.val_zero,add_zero,ite_eq_right t.val_lt.not_ge]
    rw [hp,Nat.cast_zero,add_zero] at hh
    exact hh.symm
  exact fun _ _ _ _ he => sub_left_inj.mp he

/-- A prescribed digit allows four phase settings even though the
phase range grows exponentially. -/
lemma few_turns (h : Shoal.Aperture U) (hd : d+d=w) (X : Word w) :
    (univ.filter fun a : Turn w => X ∈ shift U a).card ≤ 4 := by
  apply le_trans _ (h.low d hd (bot d X))
  apply card_le_card_of_injOn (fun a : Turn w => X - jump a)
  · intro a ha
    refine mem_cell.mpr ⟨shift_mem.mp (mem_filter.mp ha).2,?_⟩
    rw [bot_sub (by omega),jump_lo hd,sub_zero]
  exact fun _ _ _ _ he => jump_inj (sub_right_inj.mp he)

end Erdos749.Narrows
