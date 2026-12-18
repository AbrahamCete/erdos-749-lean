import Erdos749.CubeSelection

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Cube

/-!
Compatibility over growing finite sets of variables. A product indexed
by a finite subset is a squarefree monomial in the chosen primes.
-/

variable {P : ℕ → Finset ℕ} {n : ℕ}

def first (P : ℕ → Finset ℕ) (n : ℕ) := fun i : Fin n => P i.val

def cut (x : Choice P) (n : ℕ) : Choice (first P n) := fun i => x i.val

def word (A : Fin 4 → Finset ℕ) (n : ℕ) :=
  fun i : Fin n => univ.filter (fun j => i.val ∈ A j)

lemma word_entry (x : Choice P) (A : Fin 4 → Finset ℕ) (j : Fin 4)
    (h : A j ⊆ range n) : entry (cut x n) (word A n) j = mult x (A j) := by
  let f := fun i : ℕ => if i ∈ A j then (x i).val else 1
  have he : (range n).filter (· ∈ A j) = A j := by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp fun hi => h hi)
  calc
    _ = ∏ i : Fin n, f i.val := by
      unfold entry mult row
      rw [prod_filter]
      simp [word,cut,f]
    _ = ∏ i ∈ range n, f i := Fin.prod_univ_eq_prod_range f n
    _ = mult x (A j) := by
      unfold f
      rw [← prod_filter,he]
      rfl

def good (P : ℕ → Finset ℕ) (n : ℕ) : Set (Choice P) :=
  {x | ∀ A : Fin 4 → Finset ℕ, (∀ j, A j ⊆ range n) →
    mult x (A 0) + mult x (A 1) = mult x (A 2) + mult x (A 3) →
      mult x (A 0) = mult x (A 2) ∨ mult x (A 0) = mult x (A 3)}

lemma good_of_choice {x : Choice P} (h : ∀ f : Fin n → Pattern, ¬Bad (cut x n) f) :
    x ∈ good P n := by
  intro A ha he
  by_contra! hh
  apply h (word A n)
  unfold Bad
  rw [word_entry x A 0 (ha 0),word_entry x A 1 (ha 1),
    word_entry x A 2 (ha 2),word_entry x A 3 (ha 3)]
  exact ⟨he,hh⟩

lemma good_decreasing (P : ℕ → Finset ℕ) (i : ℕ) : good P (i+1) ⊆ good P i := by
  intro x hx A ha
  exact hx A (fun j => (ha j).trans (range_mono (Nat.le_succ i)))

lemma good_nonempty (hp : Pools P) (hb : ∀ i, toll i ^ 16 ≤ (P i).card) (n : ℕ) :
    (good P n).Nonempty := by
  have hp' : Pools (first P n) := by
    refine ⟨fun i => hp.prime i,?_⟩
    exact fun i j q hi hj => Fin.ext (hp.separate i j q hi hj)
  obtain ⟨y,hy⟩ := finite_choice hp' (w := fun i : Fin n => toll i)
    (fun i => toll_big i) (fun i => hb i) (toll_sum n)
  have he (i : ℕ) : (P i).Nonempty :=
    card_pos.mp ((pow_pos (lt_trans (by decide : 0 < 1) (toll_big i)) 16).trans_le (hb i))
  let x : Choice P := fun i => if hi : i < n then y ⟨i,hi⟩ else ⟨(P i).min' (he i),min'_mem _ _⟩
  have hx : cut x n = y := by
    funext i
    simp [cut,x,i.isLt]
  refine ⟨x,good_of_choice ?_⟩
  rw [hx]
  exact hy

end Erdos749.Cube
