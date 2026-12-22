import Erdos749.BasaltChisel

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Basalt
open Packets Fault

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}

def corner (d : Fin k → ℕ) (x : ℕ) (a : Fin k → Bool) :=
  x + ∑ i, if a i then d i else 0

/-- A disjoint family of proper additive cubes sharing one entire
list of directions. All cube vertices are actual points of F. -/
structure Packing (F G : Finset ℕ) (d : Fin k → ℕ) : Prop where
  positive : ∀ i, 0 < d i
  inside : ∀ x ∈ G, ∀ a, corner d x a ∈ F
  unique : ∀ x ∈ G, ∀ y ∈ G, ∀ a b, corner d x a = corner d y b → x = y ∧ a = b

lemma trivial_pack (F : Finset ℕ) : Packing F F (Fin.elim0 : Fin 0 → ℕ) := by
  refine ⟨fun i => Fin.elim0 i,fun x hx a => by simpa [corner],?_⟩
  intro x hx y hy a b he
  exact ⟨by simpa [corner] using he, Subsingleton.elim ..⟩

lemma corner_cons (u : ℕ) (d : Fin k → ℕ) (x : ℕ) (a : Fin (k+1) → Bool) :
    corner (Fin.cons u d) x a =
      corner d x (fun i => a i.succ) + (if a 0 then u else 0) := by
  simp [corner,Fin.sum_univ_succ,add_comm,add_left_comm]

theorem Frame.insert {d : Fin k → ℕ} (h : Frame F G u) (hp : Packing G U d) :
    Packing F U (Fin.cons u d) := by
  refine ⟨Fin.cases (by simpa using h.pos) (fun i => by simpa using hp.positive i),?_,?_⟩
  · intro x hx a
    rw [corner_cons]
    split
    · exact h.right _ (hp.inside x hx _)
    · rw [add_zero];exact h.left (hp.inside x hx _)
  · intro x hx y hy a b he
    rw [corner_cons,corner_cons] at he
    have h₀ : a 0 = b 0 := by
      cases ha : a 0 <;> cases hb : b 0 <;> simp [ha,hb] at he ⊢
      · exact h.apart _ (hp.inside y hy (fun i => b i.succ))
          (he ▸ hp.inside x hx (fun i => a i.succ))
      · exact h.apart _ (hp.inside x hx (fun i => a i.succ))
          (he.symm ▸ hp.inside y hy (fun i => b i.succ))
    rw [h₀] at he
    obtain ⟨hxy,ht⟩ := hp.unique x hx y hy _ _ (Nat.add_right_cancel he)
    exact ⟨hxy,funext (Fin.cases h₀ (fun i => congrFun ht i))⟩

lemma corner_pair (d : Fin k → ℕ) (x : ℕ) (a : Fin k → Bool) :
    corner d x a + corner d x (fun i => !(a i)) = x+x + ∑ i, d i := by
  rw [corner,corner,add_add_add_comm,← Finset.sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  cases a i <;> simp

theorem Packing.cap {d : Fin k → ℕ} (h : Packing F G d) (hg : G.Nonempty) :
    2^k ≤ height F := by
  obtain ⟨x,hx⟩ := hg
  refine le_trans ?_ (le_height F (x+x+∑ i, d i))
  have he : (univ : Finset (Fin k → Bool)).card = 2^k := by simp
  rw [← he]
  exact card_le_card_of_injOn (fun a =>
    (corner d x a,corner d x (fun i => !(a i))))
    (fun a _ => mem_solutions.mpr ⟨⟨h.inside _ hx _,h.inside _ hx _⟩,corner_pair d x a⟩)
    (fun _ _ _ _ ha => (h.unique _ hx _ hx _ _ (Prod.mk.inj ha).1).2)

end Erdos749.Basalt
