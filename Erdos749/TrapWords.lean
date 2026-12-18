import Erdos749.TrapWindows

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

/-!
Sharpness via base-sixteen words with at most k nonzero digits,
each equal to four. Relative to the last member, the preceding
members of a falling pattern use distinct bits of that last member.
-/

def code (F : Finset ℕ) := ∑ i ∈ F, 4*16^i

def words (k : ℕ) := {x | ∃ F : Finset ℕ, F.card ≤ k ∧ code F = x}

lemma full_code (s : ℕ) : 15*code (range s)+4 = 4*16^s := by
  induction s with
  | zero => simp [code]
  | succ s ih =>
    unfold code at *
    rw [sum_range_succ,pow_succ]
    omega

lemma code_lt (h : F ⊆ range s) : code F < 16^s := by
  have hh : code F ≤ code (range s) :=
    sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)
  have := full_code s
  omega

lemma separation (h : i ∈ G \ F) (hl : (F \ G) ⊆ range i) (hu : (G \ F) ⊆ range (i+1)) :
    code F + 3*16^i < code G ∧ code G < code F + 5*16^i := by
  have h₁ : code (F \ G) + code (F ∩ G) = code F := by
    unfold code
    rw [← sum_union (by exact disjoint_sdiff_inter (s := F) (t := G)),sdiff_union_inter]
  have h₂ : code (G \ F) + code (F ∩ G) = code G := by
    rw [inter_comm]
    unfold code
    rw [← sum_union (by exact disjoint_sdiff_inter (s := G) (t := F)),sdiff_union_inter]
  have hh : (G \ F).erase i ⊆ range i := by
    intro x hx
    obtain ⟨hb,hx⟩ := mem_erase.mp hx
    exact mem_range.mpr (by have := mem_range.mp (hu hx); omega)
  have ht : code ((G \ F).erase i) + 4*16^i = code (G \ F) := sum_erase_add _ _ h
  have := code_lt hl
  have := code_lt hh
  omega

lemma largest_delta (h : F ≠ G) :
    (∃ i ∈ G, code F + 3*16^i < code G ∧ code G < code F + 5*16^i) ∨
    (∃ i ∈ F, code G + 3*16^i < code F ∧ code F < code G + 5*16^i) := by
  let W := (F \ G) ∪ (G \ F)
  have hw : W.Nonempty := by
    by_contra! hh
    apply h
    ext x
    have hu : x ∉ W := by simp [hh]
    exact ⟨fun hx => by
      by_contra hn
      exact hu (mem_union_left _ (mem_sdiff.mpr ⟨hx,hn⟩)),fun hx => by
      by_contra hn
      exact hu (mem_union_right _ (mem_sdiff.mpr ⟨hx,hn⟩))⟩
  let i := W.max' hw
  have hu : (F \ G) ⊆ range (i+1) :=
    fun x hx => mem_range.mpr (Nat.lt_succ_iff.mpr (le_max' W x (mem_union_left _ hx)))
  have hv : (G \ F) ⊆ range (i+1) :=
    fun x hx => mem_range.mpr (Nat.lt_succ_iff.mpr (le_max' W x (mem_union_right _ hx)))
  have ht {T : Finset ℕ} (ht : T ⊆ range (i+1)) (hi : i ∉ T) : T ⊆ range i := by
    intro x hx
    exact mem_range.mpr (by
      have := mem_range.mp (ht hx)
      have : x ≠ i := fun he => hi (he ▸ hx)
      omega)
  rcases mem_union.mp (show i ∈ W from max'_mem _ _) with hi|hi
  · have hh := mem_sdiff.mp hi
    exact Or.inr ⟨i,hh.1,separation hi (ht hv fun hx => hh.2 (mem_sdiff.mp hx).1) hu⟩
  · have hh := mem_sdiff.mp hi
    exact Or.inl ⟨i,hh.1,separation hi (ht hu fun hx => hh.2 (mem_sdiff.mp hx).1) hv⟩

end Erdos749.Trap
