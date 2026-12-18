import Erdos749.TrapLayout

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

namespace Layout
variable {P : Finset (Finset ℕ)}

def fits (P : Finset (Finset ℕ)) (H : ℕ) := ∀ T ∈ P, T ⊆ range H
def center (H : ℕ) (T : Item P) := start H (some T)+H

def piece (F : Finset ℕ) (H : ℕ) : Option (Item P) → Finset ℕ
  | none => F
  | some T => reflected T.val (center H T)

def vault (F : Finset ℕ) (H : ℕ) (P : Finset (Finset ℕ)) :=
  warehouse (piece (P := P) F H)

lemma located (hp : fits P H) (hf : F ⊆ range H) :
    situated (piece (P := P) F H) H tag := by
  intro i x hx
  cases i with
  | none =>
    have hh := (mem_range.mp (hf hx)).le
    simpa [tag,index,address] using hh
  | some T =>
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have := mem_range.mp (hp _ T.property ha)
    change start H (some T) ≤ center H T - a ∧ center H T - a ≤ start H (some T)+H
    unfold center
    omega

lemma piece_sub (F : Finset ℕ) (H : ℕ) (i : Option (Item P)) :
    piece F H i ⊆ vault F H P :=
  fun _ hx => mem_biUnion.mpr ⟨i,mem_univ _,hx⟩

lemma sub (F : Finset ℕ) (H : ℕ) (P : Finset (Finset ℕ)) : F ⊆ vault F H P :=
  piece_sub F H none

lemma realizes (F : Finset ℕ) (hp : fits P H) (T : Item P) {x : ℕ} (hx : x ∈ T.val) :
    x ≤ center H T ∧ center H T-x ∈ vault F H P :=
  ⟨(mem_range.mp (hp _ T.property hx)).le.trans (Nat.le_add_left _ _),
    piece_sub F H (some T) (mem_image_of_mem _ hx)⟩

lemma freeze (hp : fits P H) (hf : F ⊆ range N) (hn : N ≤ H) :
    vault F H P ∩ range N = F := by
  refine Subset.antisymm ?_ (subset_inter (sub _ _ _) hf)
  intro x hx
  obtain ⟨hh,ht⟩ := mem_inter.mp hx
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hh
  cases i with
  | none => exact hi
  | some T =>
    have hu : start H (some T) ≤ x :=
      (located hp (hf.trans (range_mono hn)) _ _ hi).1
    have := start_large H T
    have := mem_range.mp ht
    omega

lemma cap (hp : fits P H) (hf : F ⊆ range H) (hc : 4 ≤ c)
    (hd : ∀ n, ways F F n ≤ c)
    (ha : ∀ T : Item P, compatible F (piece F H (some T)) 2)
    (hb : ∀ T U : Item P, compatible (piece F H (some T)) (piece F H (some U)) 2) :
    ∀ n, ways (vault F H P) (vault F H P) n ≤ c := by
  apply warehouse_cap (located hp hf) (tag_unique P) hc
  · intro i n
    cases i with
    | none => exact hd n
    | some T => exact ((hb T T).finite n).trans (by omega)
  · intro i j h
    cases i with
    | none =>
      cases j with
      | none => exact (h rfl).elim
      | some T => exact (ha T).finite
    | some T =>
      cases j with
      | none => exact (ha T).symm.finite
      | some U => exact (hb T U).finite

end Layout

end Erdos749.Trap
