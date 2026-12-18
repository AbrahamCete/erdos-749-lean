import Erdos749.CubeReuse

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Multiplicative

variable {F G : Finset ℕ} {C H L : ℕ}

variable {I : Type} [Fintype I] {D : I → Finset ℕ}

/-!
View a product of digit sets as a one-dimensional additive set. Each
coordinate inherits its ordered cap by fixing all the others.
-/

def encode (D : I → Finset ℕ) (z : Cube.Choice D) := ∏ i, (z i).val

def box (D : I → Finset ℕ) : Finset ℕ := univ.image (encode D)

lemma inherit_cap {m : ℕ} (hm : 0 < m) (he : ∀ x ∈ G, x*m ∈ F)
    (hc : ∀ n, ways F F n ≤ C) (n : ℕ) : ways G G n ≤ C := by
  refine LE.le.trans ?_ (hc (n*m))
  apply card_le_card_of_injOn (fun p : Pair => (p.1*m,p.2*m))
  · intro p hp
    obtain ⟨⟨hx,hy⟩,hh⟩ := mem_solutions.mp hp
    exact mem_solutions.mpr ⟨⟨he _ hx,he _ hy⟩,by simp only [← add_mul,hh]⟩
  intro p _ q _ h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right hm h.1) (Nat.eq_of_mul_eq_mul_right hm h.2)

lemma digit_copy (hd : ∀ i, 2 ≤ (D i).card) (hp : ∀ i, ∀ x ∈ D i, 0 < x)
    (i : I) : ∃ m : ℕ, 0 < m ∧ ∀ x ∈ D i, x*m ∈ box D := by
  have hn (j : I) : (D j).Nonempty := card_pos.mp (lt_of_lt_of_le (by decide) (hd j))
  let z : Cube.Choice D := fun j => ⟨_,(hn j).choose_spec⟩
  let m := ∏ j ∈ univ.erase i, (z j).val
  have hm : 0 < m := prod_pos fun j _ => hp j _ (z j).property
  refine ⟨m,hm,?_⟩
  intro x hx
  let w := Function.update z i (⟨x,hx⟩ : ↥(D i))
  refine mem_image.mpr ⟨w,mem_univ _,?_⟩
  rw [encode,← mul_prod_erase _ _ (mem_univ i)]
  congr 1
  · simp [w]
  · exact prod_congr rfl fun j hj => by simp [w,(mem_erase.mp hj).1]

end Erdos749.Multiplicative
