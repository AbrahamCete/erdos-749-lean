import Erdos749.FourthGeneric

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Fourth

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {p q t L : ℕ} {V : Finset ℕ}

/-! A packet can be appended at a specified width. Separation of the
three sum ranges preserves the Sidon property of the whole sequence. -/

lemma shift (h : compatible D F c) (u : ℕ) : compatible D (translate F u) c := by
  intro n
  have hh : (box D (n+1) : Set ℕ) ⊆ D := fun _ hx => (mem_box.mp hx).2
  exact (ways_mono Subset.rfl (fun _ hx => (mem_box.mp hx).2) n).trans
    (ways_translate (h.mono hh (Set.Subset.refl _)).finite u n)

lemma old_size (he : E ⊆ range (t^2/8)) (hc : ∀ n, ways E E n ≤ 2) :
    compatible D E t := by
  have hh := (support_gain hc).trans
    (Nat.mul_le_mul_left _ (card_le_card (support_range he)))
  rw [card_range] at hh
  have ht : E.card ≤ t := by
    have hu : E.card^2 ≤ t^2 := by omega
    nlinarith
  exact compatible.of_test fun _ _ h _ => (card_le_card (fun _ hx => h _ hx)).trans ht

lemma cross (he : E ⊆ range M) (hf : spaced F M) (n : ℕ) : ways E F n ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨⟨ha,hb⟩,h₁⟩ := mem_solutions.mp hx
  obtain ⟨⟨hc,hd⟩,h₂⟩ := mem_solutions.mp hy
  have := mem_range.mp (he ha)
  have := mem_range.mp (he hc)
  rcases lt_trichotomy x.2 y.2 with h|h|h
  · have := hf _ hb _ hd h
    omega
  · exact Prod.ext (by omega) h
  · have := hf _ hd _ hb h
    omega

lemma join (he : E ⊆ range M) (hf : F ⊆ range (H+1))
    (hm : 2*M ≤ N) (hh : H+M ≤ N) (ha : ∀ n, ways E E n ≤ 2)
    (hb : ∀ n, ways F F n ≤ 2) (hs : spaced F M)
    (n : ℕ) : ways (E ∪ translate F N) (E ∪ translate F N) n ≤ 2 := by
  let G := translate F N
  refine (ways_union_left _ _ _ _).trans ((Nat.add_le_add (ways_union _ _ _ _)
    (ways_union _ _ _ _)).trans ?_)
  rw [ways_comm (translate F N) E]
  have hg (x) (hx : x ∈ G) : N ≤ x ∧ x ≤ N+H := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have := mem_range.mp (hf hy)
    omega
  have h₁ : N ≤ n → ways E E n = 0 :=
    fun h => ways_zero (fun _ hx _ hy => by
      have := mem_range.mp (he hx); have := mem_range.mp (he hy); omega)
  have h₂ : n < N ∨ 2*N ≤ n → ways E G n = 0 :=
    fun h => ways_zero (fun _ hx _ hy => by have := mem_range.mp (he hx); have := hg _ hy; omega)
  have h₃ : n < 2*N → ways G G n = 0 :=
    fun h => ways_zero (fun _ hx _ hy => by have := hg _ hx; have := hg _ hy; omega)
  have hc : ways E G n ≤ 1 := ways_translate (cross he hs) N n
  have hd : ways G G n ≤ 2 := ways_translates hb N N n
  specialize ha n
  change ways E E n + ways E G n + (ways E G n + ways G G n) ≤ 2
  omega

end Erdos749.Trap.Fourth
