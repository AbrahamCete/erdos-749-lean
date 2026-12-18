import Erdos749.AmpPalette

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Amp

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {K t J : ℕ} {V : Finset ℕ} {f : ℕ → ℕ}

/-! The mixed-cost estimate is uniform over all target sums, even
those much farther away than the cutoff on the response side. -/

variable {C : Ink → Finset ℕ}

def expense (D B : Set ℕ) (b K : ℕ) :=
  ∀ N n : ℕ, mixed D (box B N) n ^ 4 ≤ (2*K*(b+1))^4*N

lemma per_colour (hc : ∀ i ∈ inks K, ∀ n, ways (C i) (C i) n ≤ 2)
    (he : pool K C ⊆ range (t^2/8)) (hf : compatible D F (b*t)) :
    compatible D (pool K (paint C F (t^4))) (2*K*(b+1)*t) := by
  have hh (i : Ink) (hi : i ∈ inks K) : compatible D (paint C F (t^4) i) (t+b*t) := by
    unfold paint
    rw [coe_union]
    exact Fourth.combine (Fourth.old_size ((ink_sub hi).trans he) (hc i hi)) (Fourth.shift hf _)
  intro n
  let A := box D (n+1)
  have ha : (A : Set ℕ) ⊆ D := fun _ hx => (mem_box.mp hx).2
  refine (ways_mono Subset.rfl (fun _ hx => (mem_box.mp hx).2) n).trans ?_
  refine (ways_biUnion A _ _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ inks K, (t+b*t) :=
      sum_le_sum fun i hi => ((hh i hi).mono ha (Set.Subset.refl _)).finite n
    _ = _ := by rw [sum_const,ink_card,smul_eq_mul]; ring

lemma next_expense (hc : ∀ i ∈ inks K, ∀ n, ways (C i) (C i) n ≤ 2)
    (he : pool K C ⊆ range (t^2/8)) (hf : compatible D F (b*t))
    (h : expense D (pool K C) b K) :
    expense D (pool K (paint C F (t^4))) b K := by
  intro N n
  by_cases hn : N ≤ t^4
  · have hh : (box (pool K (paint C F (t^4))) N : Set ℕ) ⊆ box (pool K C) N := by
      intro x hx
      obtain ⟨hl,hu⟩ := mem_box.mp hx
      obtain ⟨i,hi,hy⟩ := mem_biUnion.mp hu
      refine mem_box.mpr ⟨hl,ink_sub hi ((mem_union.mp hy).resolve_right ?_)⟩
      intro hg
      obtain ⟨y,_,rfl⟩ := mem_image.mp hg
      have := start_ge F (t^4) i
      omega
    refine le_trans (Nat.pow_le_pow_left (ways_mono Subset.rfl ?_ n) 4) (h N n)
    exact fun _ hx => mem_box.mpr ⟨(mem_box.mp hx).1,hh (mem_box.mp hx).2⟩
  · have hm := per_colour hc he hf
    have hu : (box (pool K (paint C F (t^4))) N : Set ℕ) ⊆ pool K (paint C F (t^4)) :=
      fun _ hx => (mem_box.mp hx).2
    refine (Nat.pow_le_pow_left ((hm.mono (Set.Subset.refl _) hu) n) 4).trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (by omega)

end Erdos749.Trap.Amp
