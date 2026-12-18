import Erdos749.FlagTuning

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Flag

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {p q t L : ℕ} {V : Finset ℕ}

/-! Growth hypotheses phrased without any logarithm or fractional power. -/

def abundant (B : Set ℕ) (p q : ℕ) :=
  ∃ K : ℕ, ∀ᶠ X in atTop, X^p ≤ K * (box B X).card^q

lemma abundant.triggers (h : abundant B p q) (hg : q*depth k m < p*span k m) :
    ∀ᶠ L in atTop, minimum k m L < (box B (height k m L)).card := by
  obtain ⟨K,hK⟩ := h
  have ha : Tendsto (height k m) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun L => by
      change L ≤ _
      have := tall k m L
      omega) tendsto_id
  filter_upwards [ha.eventually hK,eventually_gt_atTop (K*(3^k)^q)]
    with L hh hl
  have ht : K * (3^k)^q < root L := by unfold root; omega
  by_contra! h
  have hu := hh.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h q))
  apply (not_lt_of_ge hu)
  calc
    _ = (K * (3^k)^q) * (root L)^(depth k m*q) := by
      rw [minimum,mul_pow,← pow_mul (root L),mul_assoc]
    _ < root L * (root L)^(depth k m*q) := Nat.mul_lt_mul_of_pos_right ht
      (Nat.pow_pos (by omega))
    _ ≤ _ := by
      rw [← pow_succ',height,← pow_mul]
      rw [mul_comm (depth k m),mul_comm (span k m)]
      exact Nat.pow_le_pow_right (by omega) hg

theorem tests_rate (h : tests D) (hg : q*(3^k-1) < p*(2*3^k)) :
    ∃ C : ℕ, 0 < C ∧ ∀ B : Set ℕ, (∀ n, sumRep B n < 2^(k+1)) → abundant B p q →
      ∃ᶠ n in atTop, n < mixed D B n ^ (C * mixed D B n) := by
  obtain ⟨m,hm⟩ := tune hg
  refine ⟨costFactor k m,by unfold costFactor span extent radixExp alphabetExp; positivity,?_⟩
  intro B hc hb
  exact test.alarm_of_many (h k m) hc (hb.triggers hm)

theorem generic_rate (hc : 4 ≤ c) :
    ∀ᶠ x in _root_.residual (Space c), ∀ k p q : ℕ,
      q*(3^k-1) < p*(2*3^k) →
      ∃ C : ℕ, 0 < C ∧ ∀ B : Set ℕ, (∀ n, sumRep B n < 2^(k+1)) → abundant B p q →
        ∃ᶠ n in atTop, n < mixed (sequence x) B n ^ (C * mixed (sequence x) B n) :=
  (generic_tests hc).mono fun _ ht _ _ _ hg => tests_rate ht hg

theorem sidon_rate (h : tests D) (hg : q < 3*p) :
    ∃ C : ℕ, 0 < C ∧ ∀ B : Set ℕ, (∀ n, sumRep B n ≤ 3) → abundant B p q →
      ∃ᶠ n in atTop, n < mixed D B n ^ (C * mixed D B n) := by
  obtain ⟨C,hC,hh⟩ := tests_rate (k := 1) (p := p) (q := q) h (by norm_num; omega)
  exact ⟨C,hC,fun B hb => hh B (fun n => Nat.lt_succ_of_le (hb n))⟩

end Erdos749.Trap.Flag
