import Erdos749.Clusters

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

/-!
A fixed test set D and its mixed companions B. No bound of any
kind is imposed on the self convolution of a companion.
-/

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

def mixed (D B : Set ℕ) (n : ℕ) :=
  ways (box D (n+1)) (box B (n+1)) n

def compatible (D B : Set ℕ) (k : ℕ) := ∀ n : ℕ, mixed D B n ≤ k

@[simp] lemma self (B : Set ℕ) (n : ℕ) : mixed B B n = sumRep B n :=
  Nat.cast_injective (R := ℝ) (reps_eq _ (Nat.lt_succ_self _))

lemma compatible.symm (h : compatible D B k) : compatible B D k := by
  intro n
  unfold mixed
  rw [ways_comm]
  exact h n

lemma compatible.mono (h : compatible D B k) {D' B' : Set ℕ}
    (hd : D' ⊆ D) (hb : B' ⊆ B) : compatible D' B' k := by
  intro n
  refine le_trans (ways_mono ?_ ?_ n) (h n)
  · intro x hx
    exact mem_box.mpr ⟨(mem_box.mp hx).1,hd (mem_box.mp hx).2⟩
  · intro x hx
    exact mem_box.mpr ⟨(mem_box.mp hx).1,hb (mem_box.mp hx).2⟩

lemma compatible.test (h : compatible D B k) (hb : ∀ x ∈ T, x ∈ B)
    (ht : ∀ x ∈ T, x ≤ n ∧ n-x ∈ D) : T.card ≤ k := by
  refine le_trans ?_ (h n)
  refine card_le_card_of_injOn (fun x => (n-x,x)) ?_ ?_
  · intro x hx
    obtain ⟨hl,hd⟩ := ht x hx
    exact mem_solutions.mpr ⟨⟨mem_box.mpr ⟨by dsimp; omega,hd⟩,mem_box.mpr ⟨by dsimp; omega,hb _ hx⟩⟩,
      Nat.sub_add_cancel hl⟩
  · exact fun _ _ _ _ he => congrArg Prod.snd he

lemma compatible.of_test (h : ∀ (T : Finset ℕ) (n : ℕ), (∀ x ∈ T, x ∈ B) →
    (∀ x ∈ T, x ≤ n ∧ n-x ∈ D) → T.card ≤ k) : compatible D B k := by
  intro n
  let Z := solutions (box D (n+1)) (box B (n+1)) n
  have he : (Z.image Prod.snd).card = Z.card := by
    refine card_image_of_injOn ?_
    intro x hx y hy he
    have := (mem_solutions.mp hx).2
    have := (mem_solutions.mp hy).2
    exact Prod.ext (by omega) he
  change Z.card ≤ k
  rw [← he]
  refine h _ n ?_ ?_
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (mem_box.mp (mem_solutions.mp hz).1.2).2
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨hd,_⟩,he⟩ := mem_solutions.mp hz
    rw [show n-z.2=z.1 by omega]
    exact ⟨by omega,(mem_box.mp hd).2⟩

lemma finite_compatible (h : ∀ n, ways E F n ≤ k) : compatible E F k := by
  intro n
  exact (ways_mono (fun _ hx => (mem_box.mp hx).2)
    (fun _ hx => (mem_box.mp hx).2) n).trans (h n)

lemma compatible.finite (h : compatible E F k) (n : ℕ) : ways E F n ≤ k := by
  refine le_trans (card_le_card ?_) (h n)
  intro z hz
  obtain ⟨⟨he,hf⟩,hs⟩ := mem_solutions.mp hz
  exact mem_solutions.mpr ⟨⟨mem_box.mpr ⟨by omega,he⟩,mem_box.mpr ⟨by omega,hf⟩⟩,hs⟩

lemma sorted_three (h : 2 < T.card) :
    ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, x < y ∧ y < z := by
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := two_lt_card_iff.mp h
  rcases hxy.lt_or_gt with h|h
  · rcases hyz.lt_or_gt with u|u
    · exact ⟨_,hx,_,hy,_,hz,h,u⟩
    · rcases hxz.lt_or_gt with v|v
      · exact ⟨_,hx,_,hz,_,hy,v,u⟩
      · exact ⟨_,hz,_,hx,_,hy,v,h⟩
  · rcases hxz.lt_or_gt with u|u
    · exact ⟨_,hy,_,hx,_,hz,h,u⟩
    · rcases hyz.lt_or_gt with v|v
      · exact ⟨_,hy,_,hz,_,hx,v,u⟩
      · exact ⟨_,hz,_,hy,_,hx,v,h⟩

end Erdos749.Trap
