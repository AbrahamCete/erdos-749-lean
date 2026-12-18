import Erdos749.AmpPigeonhole

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Amp

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {K t J : ℕ} {V : Finset ℕ} {f : ℕ → ℕ}

/-! A calendar is chosen in advance; at an obstructed width,
all responses, even with freshly chosen colourings, are tested at once. -/

structure plan (K : ℕ) (f : ℕ → ℕ) : Prop where
  start : 8 ≤ f 0
  next : ∀ i, 8*(K+6)*f i^2 ≤ f (i+1)

lemma plan.original (hf : plan K f) : Fourth.calendar f := by
  refine ⟨hf.start,fun i => le_trans ?_ (hf.next i)⟩
  exact Nat.mul_le_mul_right _ (by omega)

lemma plan.step (hf : plan K f) (i : ℕ) : (K+6)*f i^4 ≤ f (i+1)^2/8 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr
  refine le_trans ?_ (Nat.pow_le_pow_left (hf.next i) 2)
  rw [mul_pow,← pow_mul]
  have h : (8*(K+6)) ≤ (8*(K+6))^2 := Nat.le_self_pow (by decide) _
  exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right (f i^4) h)

def clock (J : ℕ) (f : ℕ → ℕ) := fun i => J*f i

lemma plan.calendar (hf : plan K f) (hj : J^4 = K+6) : Fourth.calendar (clock J f) := by
  have hp : 0 < J := Nat.pos_of_ne_zero (by intro h; rw [h] at hj; simp at hj)
  refine ⟨hf.start.trans (Nat.le_mul_of_pos_left _ hp),?_⟩
  intro i
  have h : J^2 ≤ K+6 := hj ▸ Nat.pow_le_pow_right hp (by decide : 2 ≤ 4)
  refine le_trans ?_ ((hf.next i).trans (Nat.le_mul_of_pos_left _ hp))
  unfold clock
  rw [mul_pow,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)

def sharp_on (D : Set ℕ) (K : ℕ) (g : ℕ → ℕ) :=
  ∃ᶠ i in atTop, ∀ B : Set ℕ, coloured (box B (g i^4)) K →
    (1:ℝ)/2 ≤ (B+B).partialDensity Set.univ (g i^4) →
    ∃ n : ℕ, g i^4 ≤ n ∧ n < Fourth.reach (4*K) (g i) ∧
      g i < 512*(4*K)^2*mixed D (box B (g i^4)) n

theorem generic_lower (hc : 4 ≤ c) (hk : 0 < K) (hf : Fourth.calendar f) :
    ∀ᶠ x in _root_.residual (Space c), sharp_on (sequence x) K f := by
  refine (Fourth.generic_tests hc hf.frequent).mono ?_
  intro x hx
  have hh : ∃ᶠ i in atTop, Fourth.test (sequence x) (4*K) (f i) :=
    hf.pull (hx _ (by positivity))
  refine hh.mono ?_
  intro i hi B h
  have he := hf.start.trans (hf.strict.monotone (Nat.zero_le i))
  exact high (by omega) hi hk h

end Erdos749.Trap.Amp
