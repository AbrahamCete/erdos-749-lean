import Erdos749.TrapWords

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

lemma code_inj : Function.Injective code := by
  intro F G he
  by_contra h
  rcases largest_delta h with ⟨i,_,hu,_⟩|⟨i,_,hu,_⟩ <;> omega

lemma delta (h : code F < code G) :
     ∃ i ∈ G, code F+3*16^i < code G ∧ code G < code F+5*16^i := by
  have hh : F ≠ G := fun he => h.ne (congrArg code he)
  rcases largest_delta hh with he|⟨i,_,hu,_⟩
  · exact he
  · omega

lemma special.div (h : special j) : 4 ∣ j := by
  obtain ⟨i,rfl⟩ := h
  rw [pow_succ]
  exact dvd_mul_of_dvd_right (by decide) _

lemma word_gaps (hx : a ∈ words k) (hy : b ∈ words k) (hl : a < b) : ¬reserved (b-a) := by
  obtain ⟨F,_,rfl⟩ := hx
  obtain ⟨G,_,rfl⟩ := hy
  obtain ⟨i,_,h₁,h₂⟩ := delta hl
  have hh : 2^(4*i+1) ≤ code G-code F := by
    rw [pow_succ,pow_mul]
    norm_num
    omega
  have hu : code G-code F < 2^(4*i+3) := by
    rw [pow_add,pow_mul]
    norm_num
    omega
  intro h
  have := special.div h
  have := Nat.le_log_of_pow_le (by decide : 1 < 2) hh
  have := Nat.log_lt_of_lt_pow (by omega : code G-code F ≠ 0) hu
  omega

lemma words_fall (ht : ∀ x ∈ T, x ∈ words k) (hf : falling T) : T.card ≤ k+1 := by
  by_cases hn : T.Nonempty
  · let z := T.max' hn
    have hz : z ∈ T := max'_mem T hn
    obtain ⟨G,hg,he⟩ := ht z hz
    have hh (x : ℕ) (hx : x ∈ T.erase z) :
        ∃ i ∈ G, x+3*16^i < z ∧ z < x+5*16^i := by
      obtain ⟨hn',hx'⟩ := mem_erase.mp hx
      have hl := lt_of_le_of_ne (show x ≤ z from le_max' T x hx') hn'
      obtain ⟨F,_,rfl⟩ := ht _ hx'
      rw [← he] at hl ⊢
      exact delta hl
    choose! f hu hv using hh
    have hc : (T.erase z).card ≤ G.card := by
      refine card_le_card_of_injOn f (fun x hx => hu x hx) ?_
      have hl (x : ℕ) (hx : x ∈ T.erase z) (y : ℕ) (hy : y ∈ T.erase z)
          (hxy : x < y) : f x ≠ f y := by
        intro h
        have h₁ := hv x hx
        have h₂ := hv y hy
        obtain ⟨hy',hy''⟩ := mem_erase.mp hy
        have h₃ := hf _ (mem_erase.mp hx).2 _ hy'' _ hz hxy
          (lt_of_le_of_ne (le_max' T y hy'') hy')
        rw [h] at h₁
        omega
      intro x hx y hy he
      exact le_antisymm (not_lt.mp fun h => hl _ hy _ hx h he.symm)
        (not_lt.mp fun h => hl _ hx _ hy h he)
    rw [card_erase_of_mem hz] at hc
    omega
  · simp [not_nonempty_iff_eq_empty.mp hn]

theorem words_compatible (h : oriented reserved D) (k : ℕ) : compatible D (words k) (k+1) :=
  h.companion (fun _ hx _ hy => word_gaps hx hy) (fun _ => words_fall)

theorem words_many (s k : ℕ) : s.choose k ≤ (box (words k) (2^(4*s))).card := by
  have hc : (powersetCard k (range s)).card = s.choose k := by simp
  rw [← hc]
  refine card_le_card_of_injOn code ?_ code_inj.injOn
  intro F hF
  obtain ⟨hf,hk⟩ := mem_powersetCard.mp hF
  apply mem_box.mpr
  rw [pow_mul]
  exact ⟨code_lt hf,F,hk.le,rfl⟩

/-- A single test set for which the worst possible growth of
a companion at mixed cap k+1 is exactly of order (log N)^k. -/
theorem sharp :
    ∃ D : Set ℕ, (∀ n, sumRep D n ≤ 4) ∧ ∀ k : ℕ,
      (∀ B : Set ℕ, compatible D B (k+1) →
        ∀ u s : ℕ, (window B u (2^s)).card ≤ (1+5*s)^k) ∧
      (∃ B : Set ℕ, compatible D B (k+1) ∧
        ∀ s : ℕ, s.choose k ≤ (box B (2^(4*s))).card) := by
  obtain ⟨D,h₁,h₂,_,hu⟩ := obstruction
  exact ⟨D,h₁,fun k => ⟨hu k,words k,words_compatible h₂ k,fun _ => words_many _ _⟩⟩

end Erdos749.Trap
