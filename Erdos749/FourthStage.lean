import Erdos749.FourthAppend

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Fourth

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {p q t L : ℕ} {V : Finset ℕ}

/-! The prefix bound is uniform even over targets arbitrarily far
away compared with the cutoff of the responding sequence. -/

def controlled (D B : Set ℕ) :=
  ∀ N n : ℕ, mixed D (box B N) n ^ 4 ≤ 64*N

structure stage (D : Set ℕ) (E : Finset ℕ) (t : ℕ) : Prop where
  loc : E ⊆ range (t^4)
  size : t^2 ≤ 16*E.card
  sidon : ∀ n, ways E E n ≤ 2
  cost : controlled D E

lemma bound (h : controlled D E) (hc : ∀ n, ways E E n ≤ 2)
    (he : E ⊆ range (t^2/8)) (hf : compatible D F t) :
    controlled D (E ∪ translate F (t^4/4) : Finset ℕ) := by
  intro N n
  let G := E ∪ translate F (t^4/4)
  by_cases hn : N ≤ t^4/4
  · have hh : (box G N : Set ℕ) ⊆ box E N := by
      intro x hx
      obtain ⟨hl,hu⟩ := mem_box.mp hx
      refine mem_box.mpr ⟨hl,(mem_union.mp hu).resolve_right ?_⟩
      intro hm
      obtain ⟨y,_,rfl⟩ := mem_image.mp hm
      omega
    refine le_trans (Nat.pow_le_pow_left (ways_mono Subset.rfl ?_ n) 4) (h N n)
    exact fun _ hx => mem_box.mpr ⟨(mem_box.mp hx).1,hh (mem_box.mp hx).2⟩
  · have hm : compatible D G (t+t) := by
      unfold G
      rw [coe_union]
      exact combine (old_size he hc) (shift hf _)
    have hu : (box G N : Set ℕ) ⊆ G := fun _ hx => (mem_box.mp hx).2
    refine (Nat.pow_le_pow_left ((hm.mono (Set.Subset.refl _) hu) n) 4).trans ?_
    have he : (t+t)^4 = 16*t^4 := by ring
    omega

lemma extend (hd : ∀ n, sumRep D n ≤ 4) (ht : 8 ≤ t) (he : E ⊆ range (t^2/8))
    (hc : ∀ n, ways E E n ≤ 2) (h : controlled D E) :
    ∃ G : Finset ℕ, E ⊆ G ∧ stage D G t := by
  obtain ⟨F,hf,hs,hm⟩ := sample (k := t) ht hd (by nlinarith)
  have ht' : 64 ≤ t^2 := by nlinarith
  have hh : t^2 ≤ t^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hu : 2*(t^2/8) ≤ t^4/4 := by omega
  have hv : t^4/8+t^2/8 ≤ t^4/4 := by omega
  let V := translate F (t^4/4)
  refine ⟨E ∪ V,subset_union_left,⟨?_,?_,join he hf.loc hu hv hc hf.sidon hf.gap,
    bound h hc he hm⟩⟩
  · apply union_subset (he.trans (range_mono (by omega)))
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have := mem_range.mp (hf.loc hy)
    exact mem_range.mpr (by omega)
  · have hg : V.card = F.card :=
      card_image_of_injective _ (fun _ _ => Nat.add_right_cancel)
    exact hs.le.trans (Nat.mul_le_mul_left _ (hg.ge.trans (card_le_card subset_union_right)))

end Erdos749.Trap.Fourth
