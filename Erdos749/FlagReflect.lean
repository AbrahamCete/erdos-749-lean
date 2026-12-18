import Erdos749.FlagAlphabet

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Flag

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {p q t L : ℕ} {V : Finset ℕ}

/-! Turning compatible digit slices into a finite test. -/

lemma against_old (ht : selected V q T) (hv : Alphabet V q M) (hq : 0 < q)
    (hf : F ⊆ range M) (ha : ∀ x ∈ T, x ≤ a) :
    compatible F (reflected T a) 2 := by
  obtain ⟨i,⟨f⟩⟩ := ht
  apply finite_compatible
  intro n
  apply le_trans _ (by decide : 1 ≤ 2)
  apply card_le_one.mpr
  rintro ⟨x,b⟩ hx ⟨y,d⟩ hy
  obtain ⟨⟨hx',hb⟩,he⟩ := mem_solutions.mp hx
  obtain ⟨⟨hy',hd⟩,hg⟩ := mem_solutions.mp hy
  dsimp only at hx' hb he hy' hd hg
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
  obtain ⟨v,hv',rfl⟩ := mem_image.mp hd
  have := ha u hu
  have := ha v hv'
  have := mem_range.mp (hf hx')
  have := mem_range.mp (hf hy')
  rcases lt_trichotomy u v with h|h|h
  · have := f.mark_gap (by positivity) hv hu hv' h
    omega
  · exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  · have := f.mark_gap (by positivity) hv hv' hu h
    omega

lemma reflected_bound (hc : ∀ n, ways T U n ≤ k)
    (ha : ∀ x ∈ T, x ≤ a) (hb : ∀ x ∈ U, x ≤ b) :
    compatible (reflected T a) (reflected U b) k := by
  apply finite_compatible
  intro n
  refine le_trans ?_ (hc (a+b-n))
  refine card_le_card_of_injOn (fun z : Pair => (a-z.1,b-z.2)) ?_ ?_
  · rintro ⟨x,y⟩ hx
    obtain ⟨⟨hx,hy⟩,he⟩ := mem_solutions.mp hx
    dsimp only at hx hy he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hy
    have := ha u hu
    have := hb v hv'
    apply mem_solutions.mpr
    dsimp only
    rw [Nat.sub_sub_self this]
    exact ⟨⟨by rwa [Nat.sub_sub_self (ha u hu)],hv'⟩,by omega⟩
  · intro x hx y hy he
    have hl (z) (hz : z ∈ solutions (reflected T a) (reflected U b) n) :
        z.1 ≤ a ∧ z.2 ≤ b := by
      obtain ⟨⟨h₁,h₂⟩,_⟩ := mem_solutions.mp hz
      obtain ⟨u,_,h₃⟩ := mem_image.mp h₁
      obtain ⟨v,_,h₄⟩ := mem_image.mp h₂
      omega
    have := hl x hx
    have := hl y hy
    simp only [Prod.mk.injEq] at he
    exact Prod.ext (by omega) (by omega)

lemma against_new (ht : selected V q T) (hu : selected V q U)
    (hv : Alphabet V q M) (hq : 0 < q)
    (ha : ∀ x ∈ T, x ≤ a) (hb : ∀ x ∈ U, x ≤ b) :
    compatible (reflected T a) (reflected U b) 2 := by
  exact reflected_bound (ht.mixed hu hv hq) ha hb

end Erdos749.Trap.Flag
