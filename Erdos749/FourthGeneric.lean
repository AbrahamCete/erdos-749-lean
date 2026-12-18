import Erdos749.FourthCost

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Fourth

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {p q t L : ℕ} {V : Finset ℕ}

/-! The hostile host can be fixed in advance of the response.
The schedule is prescribed before picking the residual class. -/

variable {J : ℕ → Prop}

theorem generic_tests (hc : 4 ≤ c) (hj : ∃ᶠ t in atTop, J t) :
    ∀ᶠ x in _root_.residual (Space c), ∀ d : ℕ, 0 < d →
      ∃ᶠ t in atTop, J t ∧ test (sequence x) d t := by
  apply eventually_countable_forall.mpr
  intro d
  by_cases hd : 0 < d
  · let P (j : ℕ) (F : Finset ℕ) := ∃ t ≥ j, J t ∧ test F d t
    have hp (j : ℕ) : extendible c (P j) := by
      intro N F hf h
      obtain ⟨t,ht,hu⟩ := frequently_atTop.mp hj (1024*d^2+N+j)
      have hh : N ≤ d*t := by have := Nat.le_mul_of_pos_left t hd; omega
      obtain ⟨G,_,he,hg,hw⟩ := frozen hd (by omega : 1024*d^2 ≤ t)
        (hf.trans (range_mono hh)) hc h
      have hm : F ⊆ G := he ▸ inter_subset_left
      refine ⟨G,freeze_eq hf hm ?_,hg,t,by omega,hu,hw⟩
      intro x hx hh'
      rw [← he]
      exact mem_inter.mpr ⟨hx,mem_range.mpr (hh'.trans_le hh)⟩
    refine (generic hp).mono ?_
    intro x hx _
    apply frequently_atTop.mpr
    intro j
    obtain ⟨F,⟨t,ht,hu,hh⟩,hf⟩ := hx j
    exact ⟨t,ht,hu,hh.mono hf⟩
  · exact Eventually.of_forall fun _ h => (hd h).elim

lemma subset_cap (hb : ∀ n, sumRep B n ≤ c) (hx : (F : Set ℕ) ⊆ B) (n : ℕ) :
    ways F F n ≤ c := by
  have hh : compatible B B c := fun n => (self _ _).le.trans (hb n)
  exact (hh.mono hx hx).finite n

/-- On every selected width, all sufficiently large Sidon responses
pay the fourth-root lower bound, even though each may vary freely. -/
theorem generic_lower (hc : 4 ≤ c) (hj : ∃ᶠ t in atTop, J t) :
    ∀ᶠ x in _root_.residual (Space c), ∀ d : ℕ, 0 < d →
      ∃ᶠ t in atTop, J t ∧ ∀ B : Set ℕ, (∀ n, sumRep B n ≤ 3) →
        t^2 ≤ d*(box B (t^4)).card →
        ∃ n : ℕ, t^4 ≤ n ∧ n < reach d t ∧
          t < 512*d^2*mixed (sequence x) (box B (t^4)) n := by
  refine (generic_tests hc hj).mono ?_
  intro x hx d hd
  refine (hx d hd).mono ?_
  rintro t ⟨ht,hh⟩
  refine ⟨ht,fun B hb hu => ?_⟩
  have hm := subset_cap hb (F := box B (t^4)) (fun _ h => (mem_box.mp h).2)
  simpa only [zero_add] using hh _ (box_range _ _) hm hu
    (box B (t^4)) 0 (fun _ hx => by rwa [zero_add])

end Erdos749.Trap.Fourth
