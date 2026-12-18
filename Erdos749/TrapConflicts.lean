import Erdos749.TrapCenters

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

def conflict (D : Set ℕ) (n N : ℕ) := (range N).filter (matchesAt D n)

lemma conflict_fiber (hd : ∀ n, sumRep D n ≤ 3) (n N s : ℕ) :
    ways (conflict D n N) (conflict D n N) s ≤ 3 := by
  refine le_trans ?_ (hd (2*n-s))
  rw [sumRep_eq]
  refine card_le_card_of_injOn (fun p : Pair => (n-p.1,n-p.2)) ?_ ?_
  · intro p hp
    obtain ⟨⟨hx,hy⟩,he⟩ := mem_solutions.mp hp
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hx
    obtain ⟨_,h₃,h₄⟩ := mem_filter.mp hy
    exact mem_fibers.mpr ⟨by dsimp; omega,h₂,h₄⟩
  · intro p hp q hq he
    obtain ⟨⟨h₁,h₂⟩,_⟩ := mem_solutions.mp hp
    obtain ⟨⟨h₃,h₄⟩,_⟩ := mem_solutions.mp hq
    have := (mem_filter.mp h₁).2.1
    have := (mem_filter.mp h₂).2.1
    have := (mem_filter.mp h₃).2.1
    have := (mem_filter.mp h₄).2.1
    simp only [Prod.mk.injEq] at he
    exact Prod.ext (by omega) (by omega)

lemma conflict_card (hd : ∀ n, sumRep D n ≤ 3) (n L : ℕ) :
    (conflict D n (L^2)).card ≤ 3*L := by
  let X := conflict D n (L^2)
  have hh : Set.MapsTo Erdos749.total (X ×ˢ X : Finset Pair) (range (2*L^2)) := by
    intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    have := mem_range.mp (mem_filter.mp hx).1
    have := mem_range.mp (mem_filter.mp hy).1
    exact mem_range.mpr (by unfold Erdos749.total; omega)
  have he : X.card^2 ≤ 2*L^2*3 := by
    rw [sq,← card_product,card_eq_sum_card_fiberwise hh]
    exact (sum_le_sum (s := range (2*L^2)) (fun s _ => conflict_fiber hd n _ s)).trans
      (by rw [sum_const,card_range,smul_eq_mul])
  change X.card ≤ _
  nlinarith

def forbids (D : Set ℕ) (F : Finset ℕ) (N : ℕ) :=
  (F ×ˢ F).biUnion fun p => (centers D p.1 p.2).biUnion (fun n => conflict D n N)

lemma forbids_card (hd : ∀ n, sumRep D n ≤ 3) (F : Finset ℕ) (L : ℕ) :
    (forbids D F (L^2)).card ≤ F.card^2 * (2*(3*L)) := by
  have hh (p : Pair) : ((centers D p.1 p.2).biUnion (fun n => conflict D n (L^2))).card ≤
      2*(3*L) := by
    refine card_biUnion_le.trans ((sum_le_sum (fun n _ => conflict_card hd n L)).trans ?_)
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (centers_card _ _ _)
  refine card_biUnion_le.trans ((sum_le_sum (fun p _ => hh p)).trans ?_)
  rw [sum_const,card_product,smul_eq_mul,sq]

lemma new_safe (hd : ∀ n, sumRep D n ≤ 3) (h : compatible D F 2)
    (hx : a < N) (ha : a ∉ forbids D F N) : compatible D (insert a F : Finset ℕ) 2 := by
  apply compatible.of_test
  intro T n ht hn
  have hu : ∀ x ∈ T.erase a, x ∈ (F : Set ℕ) := by
    intro x h'
    obtain ⟨hx,ht'⟩ := mem_erase.mp h'
    exact (mem_insert.mp (ht _ ht')).resolve_left hx
  by_cases hh : a ∈ T
  · by_contra! h'
    have h₁ : 1 < (T.erase a).card := by rw [card_erase_of_mem hh]; omega
    obtain ⟨x,hX,y,hY,he⟩ := one_lt_card.mp h₁
    have hf (u v : ℕ) (hU : u ∈ T.erase a) (hV : v ∈ T.erase a) (hl : u < v) : False := by
      have hh' : bridge D u v n := ⟨hl,hn _ (mem_erase.mp hU).2,hn _ (mem_erase.mp hV).2⟩
      exact ha (mem_biUnion.mpr ⟨(u,v),mem_product.mpr ⟨hu _ hU,hu _ hV⟩,
        mem_biUnion.mpr ⟨n,centers_mem hd hh',mem_filter.mpr ⟨mem_range.mpr hx,hn _ hh⟩⟩⟩)
    exact he.lt_or_gt.elim (hf x y hX hY) (hf y x hY hX)
  · rw [← erase_eq_of_notMem hh]
    exact h.test hu (fun _ hx => hn _ (mem_erase.mp hx).2)

end Erdos749.Trap
