import Erdos749.TrapTail

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

open Lift
variable {p : ℕ} [Fact p.Prime] {L : Slopes p}

def value (L : Slopes p) (r : ℕ) :=
  if r ∈ support (digit L) then r else r+modulus p

lemma value_mod (L : Slopes p) (hr : r < modulus p) : value L r % modulus p = r := by
  unfold value
  split
  · exact Nat.mod_eq_of_lt hr
  · rw [Nat.add_mod_right,Nat.mod_eq_of_lt hr]

lemma value_in (L : Slopes p) (hr : r < modulus p) : value L r ∈ support (digit L) := by
  unfold value
  split
  · assumption
  next h => exact (digit_covers L hr).resolve_left h

def send (L : Slopes p) (z : Pair) :=
  value L z.2 + modulus p*(z.1+2)

lemma send_bound (L : Slopes p) (hz : a < N/modulus p) (hr : r < modulus p) :
    send L (a,r) < N+3*modulus p := by
  have ht := (Nat.le_div_iff_mul_le mod_pos).mp (show a+1 ≤ N / modulus p from hz)
  rw [mul_comm,mul_add,mul_one] at ht
  change value L r + modulus p*(a+2) < _
  rw [mul_add,mul_comm (modulus p) 2]
  unfold value
  split <;> omega

lemma send_mem (F : Finset ℕ) (L : Slopes p) (ha : a ∈ A+A) (hr : r < modulus p) :
    send L (a,r) ∈ extend F L A + extend F L A := by
  obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_add.mp ha
  obtain ⟨u,hu,v,hv,he⟩ := mem_support.mp (value_in L hr)
  exact Set.mem_add.mpr ⟨_,Or.inr (on_tail hx hu),_,Or.inr (on_tail hy hv),
    by simp only [send,← he]; ring⟩

lemma high_support (F : Finset ℕ) (L : Slopes p) (A : Set ℕ) (N : ℕ) :
    (box (A+A) (N/modulus p)).card * modulus p ≤
      (box (extend F L A + extend F L A) (N+3*modulus p)).card := by
  let V := box (A+A) (N/modulus p) ×ˢ range (modulus p)
  have he : V.card = (box (A+A) (N/modulus p)).card*modulus p := by
    rw [show V = _ from rfl,card_product,card_range]
  rw [← he]
  refine card_le_card_of_injOn (send L) ?_ ?_
  · rintro ⟨a,r⟩ h
    obtain ⟨ha,hr⟩ := mem_product.mp h
    obtain ⟨ht,hh⟩ := mem_box.mp ha
    exact mem_box.mpr ⟨send_bound L ht (mem_range.mp hr),send_mem F L hh (mem_range.mp hr)⟩
  · rintro ⟨a,r⟩ hx ⟨b,t⟩ hy hs
    have hr : r < modulus p := mem_range.mp (mem_product.mp hx).2
    have ht : t < modulus p := mem_range.mp (mem_product.mp hy).2
    have hm := congrArg (· % modulus p) hs
    simp only [send,Nat.add_mul_mod_self_left,value_mod L hr,value_mod L ht] at hm
    subst t
    simp only [send] at hs
    have := Nat.eq_of_mul_eq_mul_left mod_pos (Nat.add_left_cancel hs)
    exact Prod.ext (by dsimp; omega) rfl

lemma box_step (A : Set ℕ) (N M : ℕ) :
    (box A (N+M)).card ≤ (box A N).card + M := by
  have hh : box A (N+M) ⊆ box A N ∪ Ico N (N+M) := by
    intro x hx
    obtain ⟨ht,ha⟩ := mem_box.mp hx
    rcases lt_or_ge x N with h|h
    · exact mem_union_left _ (mem_box.mpr ⟨h,ha⟩)
    · exact mem_union_right _ (mem_Ico.mpr ⟨h,ht⟩)
  exact (card_le_card hh).trans ((card_union_le _ _).trans (by simp))

theorem transfer (F : Finset ℕ) (L : Slopes p) (A : Set ℕ) (N : ℕ) :
    preCount (A+A) (N/modulus p) * modulus p ≤
      preCount (extend F L A + extend F L A) N + 3*modulus p := by
  unfold preCount
  exact_mod_cast (high_support F L A N).trans (box_step _ _ _)

end Erdos749.Trap
