import Erdos749.TrapVault

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {L : ℕ}

abbrev Item (L : ℕ) := Layout.Item (book L)
abbrev start (i : Option (Item L)) := Layout.start (width L) i

lemma limit_le (hl : 0 < L) : Layout.limit (book L) ≤ 2^(196*L^2) := by
  have h₁ : (book L).card ≤ (width L)^(L+2) := by
    refine card_filter_le _ _ |>.trans ?_
    rw [card_powersetCard,card_range]
    exact Nat.choose_le_pow _ _
  have hs : 65*L*(L+2)+1 ≤ 196*L^2 := by nlinarith
  unfold Layout.limit
  have ht : 0 < (width L)^(L+2) := by unfold width; positivity
  refine le_trans (b := 2^(65*L*(L+2)+1)) ?_ (Nat.pow_le_pow_right (by decide) hs)
  rw [pow_succ,pow_mul]
  unfold width at h₁ ht
  omega

lemma start_small (hl : 0 < L) (i : Option (Item L)) :
    start i + width L < reach L := by
  let C := (2:ℕ)^(196*L^2)
  have hw : 0 < width L := by unfold width; positivity
  have hu : start i + width L < 16 * width L * C^3 :=
    Layout.bound hw (limit_le hl) i
  refine hu.trans_le ?_
  unfold C width reach
  rw [← pow_mul,show 16 = (2:ℕ)^4 by decide,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith

end Erdos749.Trap
