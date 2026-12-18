import Erdos749.TrapCompletion

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

/-!
Density here refers to topology unless a counting density is named.
The dense-meagre alternative is exact and does not settle which side
of the dichotomy occurs.
-/

theorem rare {d : ℝ} (hd : 0 < d) (hc : 4 ≤ c) : IsMeagre (good c d) := by
  refine IsMeagre.mono ?_ (meagre hc)
  intro x hx
  refine ⟨sequence x,hd.trans_le hx,c,?_⟩
  intro n
  exact (self _ _).le.trans (x.property n)

def any_solution (d : ℝ) :=
  ∃ A : Set ℕ, d ≤ (A+A).lowerDensity ∧ FiniteTest.bounded A

theorem good_exists {d : ℝ} (h : Dense (good c d)) : any_solution d := by
  obtain ⟨x,hx⟩ := h.nonempty
  exact ⟨sequence x,hx,FiniteTest.bounded_iff.mpr ⟨c,x.property⟩⟩

theorem dichotomy {d : ℝ} (hd : 0 < d) :
    any_solution d ↔ ∀ᶠ c in atTop, Dense (good c d) ∧ IsMeagre (good c d) := by
  constructor
  · rintro ⟨A,ha,hb⟩
    obtain ⟨k,hk⟩ := FiniteTest.bounded_iff.mp hb
    filter_upwards [eventually_ge_atTop (144*k+48)] with c hc
    exact ⟨dense_completions ha hk hc,rare hd (by omega)⟩
  · intro h
    obtain ⟨_,he,_⟩ := h.exists
    exact good_exists he

theorem empty_or_dense {d : ℝ} (hd : 0 < d) :
    (∀ c : ℕ, good c d = ∅) ∨ ∀ᶠ c in atTop, Dense (good c d) ∧ IsMeagre (good c d) := by
  by_cases h : any_solution d
  · exact Or.inr ((dichotomy hd).mp h)
  · left
    intro c
    exact Set.eq_empty_of_forall_notMem fun x hx =>
      h ⟨sequence x,hx,FiniteTest.bounded_iff.mpr ⟨c,x.property⟩⟩

theorem dense_iff : erdos_749 ↔
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ c in atTop,
      Dense (good c (1-ε)) ∧ IsMeagre (good c (1-ε)) := by
  constructor
  · exact fun h ε he hl => (dichotomy (sub_pos.mpr hl)).mp (h ε he)
  · intro h ε he
    let η := min ε (1/2)
    have hη : 0 < η := lt_min he (by norm_num)
    have ht : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
    obtain ⟨A,ha,hb⟩ := (dichotomy (sub_pos.mpr ht)).mpr (h η hη ht)
    exact ⟨A,(sub_le_sub_left (min_le_left _ _) _).trans ha,hb⟩

theorem frozen_iff : erdos_749 ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ c in atTop, ∀ (N : ℕ) (F : Finset ℕ),
      F ⊆ range N → (∀ n, ways F F n ≤ c) →
      ∃ B : Set ℕ, box B N = F ∧ (∀ n, sumRep B n ≤ c) ∧ 1-ε ≤ (B+B).lowerDensity := by
  constructor
  · intro h ε he
    obtain ⟨A,ha,hb⟩ := h ε he
    obtain ⟨k,hk⟩ := FiniteTest.bounded_iff.mp hb
    filter_upwards [eventually_ge_atTop (144*k+48)] with c hc N F hf hh
    obtain ⟨B,h₁,h₂,h₃⟩ := complete_prefix hk hc hf hh
    exact ⟨B,h₁,h₂,ha.trans h₃⟩
  · intro h ε he
    obtain ⟨c,hc⟩ := (h ε he).exists
    obtain ⟨B,_,hb,ht⟩ := hc 0 ∅ (empty_subset _) (by simp [ways,solutions])
    exact ⟨B,ht,FiniteTest.bounded_iff.mpr ⟨c,hb⟩⟩

end Erdos749.Trap
