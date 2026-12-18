import Erdos749.PrimePairs

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Cube

variable {Q n i j x y : ℕ}

/-!
One sequence of pairwise distinct primes of polynomial height, grouped
in close pairs, with all squarefree products additively Sidon.
-/

def scale (n : ℕ) := n+4096

lemma toll_power (i : ℕ) : toll i ^ 16 ≤ scale (i/2)^48 := by
  let Q := scale (i/2)
  have he : 4096 ≤ Q := by unfold Q scale; omega
  have h₁ : i+1 ≤ 2*Q := by unfold Q scale; omega
  have h₂ : i+2 ≤ 2*Q := by unfold Q scale; omega
  have hh : toll i ≤ Q^3 := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left 1024 h₁) h₂).trans ?_
    exact (show 1024*(2*Q)*(2*Q) = 4096*Q^2 by ring).trans_le
      ((Nat.mul_le_mul_right _ he).trans_eq (pow_succ' Q 2).symm)
  exact (Nat.pow_le_pow_left hh 16).trans_eq (by rw [← pow_mul])

theorem private_pools :
    ∃ P : ℕ → Finset ℕ, Pools P ∧ (∀ i, toll i ^ 16 ≤ (P i).card) ∧
      ∀ n : ℕ, PairPools (scale n) (P (2*n)) (P (2*n+1)) := by
  have h (n : ℕ) := pair_pools (show 4096 ≤ scale n by unfold scale; omega)
  choose S T ht using h
  let P := fun i : ℕ => if i%2=0 then S (i/2) else T (i/2)
  have hs (i : ℕ) : P i ⊆ slots (scale (i/2)) := by
    unfold P
    split
    · exact (ht _).left
    · exact (ht _).right
  refine ⟨P,⟨?_,?_⟩,?_,?_⟩
  · intro i q hq
    exact (slot_bounds (by unfold scale; omega) (hs i hq)).1
  · intro i j q hi hj
    have hu : i/2 = j/2 := by
      rcases lt_trichotomy (i/2) (j/2) with h|h|h
      · exact False.elim (slot_separate (by unfold scale; omega) (hs i hi) (hs j hj))
      · exact h
      · exact False.elim (slot_separate (by unfold scale; omega) (hs j hj) (hs i hi))
    unfold P at hi hj
    rw [hu] at hi
    split_ifs at hi hj
    · omega
    · exact False.elim ((disjoint_left.mp (ht _).apart) hi hj)
    · exact False.elim ((disjoint_left.mp (ht _).apart) hj hi)
    · omega
  · intro i
    apply (toll_power i).trans
    unfold P
    split
    · exact (ht _).sizes.1
    · exact (ht _).sizes.2
  · intro n
    simpa [P,show (2*n+1)/2=n by omega] using ht n

structure Series (x : ℕ → ℕ) : Prop where
  prime : ∀ i, Nat.Prime (x i)
  injective : Function.Injective x
  large : ∀ i, 8 ≤ x i
  bound : ∀ i, x i ≤ scale (i/2)^64
  near : ∀ n, max (x (2*n)) (x (2*n+1)) * (n+2)^2 ≤
    min (x (2*n)) (x (2*n+1)) * ((n+2)^2+1)
  sidon : Sidon (products x)

lemma near_small {a b : ℕ} (hn : b*scale n^2 ≤ a*(scale n^2+1)) :
    b*(n+2)^2 ≤ a*((n+2)^2+1) := by
  have hh := Nat.mul_le_mul_left (b-a)
    (Nat.pow_le_pow_left (show n+2 ≤ scale n by unfold scale; omega) 2)
  rw [Nat.sub_mul,Nat.sub_mul] at hh
  rw [mul_add,mul_one] at hn ⊢
  omega

theorem prime_series : ∃ x : ℕ → ℕ, Series x := by
  obtain ⟨P,hp,ht,hu⟩ := private_pools
  obtain ⟨x,hx,hs⟩ := cube_selection hp ht
  have hh (i : ℕ) : x i ∈ slots (scale (i/2)) := by
    rcases (show i=2*(i/2) ∨ i=2*(i/2)+1 by omega) with he|he
    · exact (hu (i/2)).left (by rw [← he]; exact hx i)
    · exact (hu (i/2)).right (by rw [← he]; exact hx i)
  have hb (i) := slot_bounds (show 4096 ≤ scale (i/2) by unfold scale; omega) (hh i)
  refine ⟨x,fun i => (hb i).1,?_,?_,fun i => (hb i).2.2,?_,hs⟩
  · exact fun i j he => hp.separate i j (x i) (hx i) (by rw [he]; exact hx j)
  · intro i
    refine LE.le.trans ?_ (hb i).2.1
    exact (show 8 ≤ scale (i/2) by unfold scale; omega).trans
      (Nat.le_self_pow (by decide : 60 ≠ 0) _)
  · intro n
    have h₁ : x (2*n) ∈ P (2*n) ∪ P (2*n+1) := mem_union_left _ (hx _)
    have h₂ : x (2*n+1) ∈ P (2*n) ∪ P (2*n+1) := mem_union_right _ (hx _)
    rcases le_total (x (2*n)) (x (2*n+1)) with h|h
    · rw [min_eq_left h,max_eq_right h]
      exact near_small ((hu n).near _ h₁ _ h₂)
    · rw [min_eq_right h,max_eq_left h]
      exact near_small ((hu n).near _ h₂ _ h₁)

end Erdos749.Cube
