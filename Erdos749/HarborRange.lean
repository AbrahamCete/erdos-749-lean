import Erdos749.HarborShell
import Erdos749.Threshold

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Harbor
open Trellis

open scoped BigOperators Pointwise
open Function
variable {n l m x y t : ℕ} {S T : Finset (Word n)}

variable {F : State}

lemma lift_sum (hl : 3*4^n ≤ t) (hu : t < 12*4^n)
    (h : 0 < mixed S S (t : Word n)) :
    ∃ a ∈ shell S, ∃ b ∈ shell S, a+b = t := by
  obtain ⟨x,hx,y,hy,he⟩ := mixed_hit.mp h
  have ha := x.val_lt
  have hb := y.val_lt
  have ht : x.val + y.val ≤ t := by omega
  have hz : ((t-(x.val+y.val) : ℕ) : Word n) = 0 := by
    rw [Nat.cast_sub ht, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, he, sub_self]
  obtain ⟨a, hea⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have h₁ : 2 ≤ a := by
    by_contra! h
    have := Nat.mul_le_mul_left (4^n) (show a ≤ 1 by omega)
    omega
  have h₂ : a ≤ 11 := by
    by_contra! h
    have := Nat.mul_le_mul_left (4^n) (show 12 ≤ a by omega)
    omega
  refine ⟨_,member_lift ha (by rwa [ZMod.natCast_zmod_val]) le_rfl (by decide),
    _,member_lift hb (by rwa [ZMod.natCast_zmod_val]) (by omega : 1 ≤ a-1) (by omega),?_⟩
  rw [Nat.sub_mul, Nat.mul_comm a]
  omega

lemma lift_interval (hl : 3*4^n ≤ t) (hu : t < 3*4^(n+1))
    (h : 0 < mixed (F n) (F n) (t : Word n)) : t ∈ pile F + pile F := by
  rw [pow_succ] at hu
  obtain ⟨a, ha, b, hb, he⟩ := lift_sum hl (by omega) h
  exact Set.mem_add.mpr ⟨a,⟨n,ha⟩,b,⟨n,hb⟩,he⟩

def skipped (F : State) (n : ℕ) :=
  (Ico (3*4^n) (3*4^(n+1))).filter fun t => t ∉ pile F + pile F

lemma skipped_card (F : State) (n : ℕ) :
    (skipped F n).card ≤ lost (F n) * 12 := by
  apply by_residue _ id _
  · exact fun _ _ _ _ h => h
  · intro a ha
    have hh := (mem_Ico.mp (mem_filter.mp ha).1).2
    rw [pow_succ] at hh
    change a < _
    omega
  · intro a ha
    obtain ⟨hi,h⟩ := mem_filter.mp ha
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    exact Nat.eq_zero_of_not_pos
      (fun hh => h (lift_interval (mem_Ico.mp hi).1 (mem_Ico.mp hi).2 hh))

lemma cover_prefix (F : State) (n : ℕ) :
    #{x ∈ range (3*4^n) | x ∉ pile F + pile F} ≤ 3 +
      ∑ i ∈ range n, lost (F i)*12 := by
  induction n with
  | zero =>
    simp only [pow_zero, mul_one, range_zero, sum_empty, add_zero]
    exact (card_filter_le _ _).trans (card_range _).le
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc]
    refine le_trans ?_ (Nat.add_le_add ih (skipped_card F n))
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro x hx
    obtain ⟨hr,hs⟩ := mem_filter.mp hx
    rcases lt_or_ge x (3*4^n) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr h, hs⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨h, mem_range.mp hr⟩, hs⟩)

end Erdos749.Harbor
