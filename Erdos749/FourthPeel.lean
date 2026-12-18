import Erdos749.FlagCombined
import Erdos749.TrapReach

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Fourth

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {p q t L : ℕ} {V : Finset ℕ}

/-!
If a large group of letters meets D at one target, its reflection is
a translate of a subset of D and costs at most c at *every* target.
Peel off such groups until the unreflected remainder is safe.
-/

lemma combine (ha : compatible D A a) (hb : compatible D B b) :
    compatible D (A ∪ B) (a+b) := by
  intro n
  have he : box (A ∪ B) (n+1) = box A (n+1) ∪ box B (n+1) := by
    ext x
    simp only [mem_box,Set.mem_union,mem_union,and_or_left]
  unfold mixed
  rw [he]
  exact (ways_union _ _ _ _).trans (Nat.add_le_add (ha n) (hb n))

lemma opposite (hc : ∀ n, sumRep D n ≤ c) (ht : T ⊆ range (M+1))
    (hu : ∀ x ∈ T, matchesAt D n x) :
    compatible D (reflected T M) c := by
  apply compatible.of_test
  intro U r hf hm
  refine le_trans ?_ (hc (r+n-M))
  rw [sumRep_eq]
  refine card_le_card_of_injOn (fun x => (r-x,n-(M-x))) ?_ ?_
  · intro x hx
    obtain ⟨hl,hd⟩ := hm x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (hf _ hx)
    obtain ⟨he,hz⟩ := hu y hy
    have := mem_range.mp (ht hy)
    exact mem_fibers.mpr ⟨by dsimp; omega,hd,by dsimp; rwa [show M-(M-y) = y by omega]⟩
  · intro x hx y hy he
    have := (hm x hx).1
    have := (hm y hy).1
    simp only [Prod.mk.injEq] at he
    omega

theorem peel (hc : ∀ n, sumRep D n ≤ c) (hf : F ⊆ range (M+1)) (k : ℕ) :
    ∃ U ⊆ F, compatible D U k ∧
      ∃ j : ℕ, j*(k+1) ≤ (F \ U).card ∧ compatible D (reflected (F \ U) M) (j*c) := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases h : compatible D F k
    · refine ⟨F,Subset.rfl,h,0,by simp,?_⟩
      intro n
      simp [mixed,reflected,box,ways,solutions]
    unfold compatible at h
    push Not at h
    obtain ⟨n,hn⟩ := h
    let T := F ∩ conflict D n (M+1)
    have ht : T ⊆ F := inter_subset_left
    have hs : k+1 ≤ T.card := hn.trans_le (mixed_slice hf n)
    have he := sdiff_ssubset ht (card_pos.mp (by omega))
    obtain ⟨U,hu,h₁,j,h₂,h₃⟩ := ih _ he (sdiff_subset.trans hf)
    have ha : U ⊆ F := hu.trans sdiff_subset
    have hh : F \ U = ((F \ T) \ U) ∪ T := by
      ext x
      simp only [Finset.mem_sdiff,mem_union]
      have hv : x ∈ U → x ∈ F ∧ x ∉ T := fun hx => Finset.mem_sdiff.mp (hu hx)
      have := @ht x
      tauto
    refine ⟨U,ha,h₁,j+1,?_,?_⟩
    · rw [hh,card_union_of_disjoint (by
        exact disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 h'),
        add_mul,one_mul]
      exact Nat.add_le_add h₂ hs
    · have h₄ := opposite hc (ht.trans hf)
        (n := n) (fun _ hx => (mem_filter.mp (mem_inter.mp hx).2).2)
      rw [hh,reflected,image_union,coe_union,add_mul,one_mul]
      exact combine h₃ h₄

end Erdos749.Trap.Fourth
