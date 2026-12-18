import Erdos749.FlagScale

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Flag

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {p q t L : ℕ} {V : Finset ℕ}

/-!
A quantitative test of *bounded-self-cap* responders. For k = m
the trigger size is strictly subcritical (twice depth < span), and
the horizon grows only as L to a constant times L.
-/

def test (D : Set ℕ) (k m L : ℕ) :=
  ∀ T ⊆ range (height k m L), Cap T k → minimum k m L < T.card →
    ∀ B : Set ℕ, ∀ u : ℕ, (∀ x ∈ T, u+x ∈ B) →
    ∃ n : ℕ, u+height k m L ≤ n ∧ n < u+horizon k m L ∧ L < mixed D B n

lemma test.mono (ht : test D k m L) (hd : D ⊆ A) : test A k m L := by
  intro T hs hc hh B u hu
  obtain ⟨n,h₁,h₂,h₃⟩ := ht T hs hc hh B u hu
  refine ⟨n,h₁,h₂,h₃.trans_le (ways_mono ?_ Subset.rfl _)⟩
  intro x hx
  exact mem_box.mpr ⟨(mem_box.mp hx).1,hd (mem_box.mp hx).2⟩

theorem frozen (k m : ℕ) (hl : 1 < L) (hf : F ⊆ range L)
    (hc : 4 ≤ c) (hd : ∀ n, ways F F n ≤ c) :
    ∃ G : Finset ℕ, G ⊆ range (horizon k m L) ∧ G ∩ range L = F ∧
      (∀ n, ways G G n ≤ c) ∧ test G k m L := by
  obtain ⟨V,hv,hm,hb⟩ := alphabet m hl
  have hh : L ≤ height k m L := by have := tall k m L; omega
  have hq : 0 < radix m L := by unfold radix root; positivity
  obtain ⟨G,hs,hf',hc',hg⟩ :=
    install (H := height k m L) hv hq hl (by have := tall k m L; omega) hh hf hc hd
  refine ⟨G,hs,hf',hc',?_⟩
  intro T hs hC ht B u hu
  obtain ⟨U,hU,h'⟩ := includes hv hl hm hb hs hC ht
  exact hg U hU B u (fun x hx => hu x (h' hx))

end Erdos749.Trap.Flag
