import Erdos749.CascadeTower

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade

namespace Tower
variable {a : Tower} {i N : ℕ}

lemma Valid.stages (h : a.Valid) (N : ℕ) :
    ∃ R : Row (ambient a.D), (∀ i < a.m, Excellent (a.state N) a.D (a.layer i) R) ∧
      ∃ X, Stock (a.state N) R X (a.e 0) (a.b 0) 0 (toll 0) 2 := by
  obtain ⟨hg,hm,hd⟩ := period (a := a) (N := N)
  have hc : 5 ≤ (a.c 0).e := le_trans (by decide : 5 ≤ 6) (h.many _ (by omega))
  have hp : 2^a.D ≤ ambient a.D := by have := (ambient_bounds a.D).2.1; omega
  have hb (i) (hi : i < a.m) : (a.layer i).H ≤ a.D := by
    rw [h.width i hi]
    exact h.size _ hi
  obtain ⟨R,hr,hq⟩ := simultaneous a.layer (a.c 0) hp hb
    (h.base_b.le.trans (h.size 0 (Nat.zero_le _))) hm hd (by
      intro k l hkl hx
      exact Clock.affordable _ (h.positive.trans (hg.trans hkl.1)) hkl.2.1
        hc h.base_room hx h.base_pay)
  have hs := Clock.base (a.c 0) hc (first (Nat.zero_le _)) h.positive hq
  rw [h.base_e,h.base_b] at hs
  exact ⟨R,hr,hs.normalize⟩

lemma Valid.run (h : a.Valid) (N : ℕ) :
    ∃ (R : Row (ambient a.D)) (X : Book),
      Stock (a.state N) R X (a.e a.m) a.D 0 (toll a.m) (2*2^a.m) := by
  obtain ⟨R,hr,X,hX⟩ := h.stages N
  refine ⟨R,?_⟩
  suffices ∀ i ≤ a.m, ∃ Y, Stock (a.state N) R Y (a.e i) (a.b i) 0 (toll i) (2*2^i) from
    this _ le_rfl
  intro i hi
  induction i with
  | zero => simpa only [pow_zero,mul_one] using (show ∃ Y,
      Stock (a.state N) R Y (a.e 0) (a.b 0) 0 (toll 0) 2 from ⟨X,hX⟩)
  | succ i ih =>
    obtain ⟨Y,hy⟩ := ih (by omega)
    have hp : 2*(a.layer i).A < ambient a.D := by
      refine lt_of_le_of_lt ?_ (ambient_bounds _).2.1
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_right (by decide)
      have hh := (h.width i hi).le.trans (h.size (i+1) hi)
      unfold Level.H at hh
      omega
    obtain ⟨Z,hz⟩ := (a.layer i).step hy hp (first hi) period.1 (by decide)
      (Nat.zero_le _) (h.many _ hi) (fun _ _ _ => h.balanced hi)
      (fun _ _ => h.payment hi) (hr i hi)
    rw [h.rate i hi,h.width i hi] at hz
    rw [show toll (i+1) = toll i+24+3 by unfold toll; omega,
      show 2*2^(i+1) = 2*(2*2^i) by ring]
    exact hz.normalize

/-- A valid finite tower proves a single infinite set with every
exponent below its final rate-to-width ratio. -/
theorem Valid.growth (h : a.Valid) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2*a.g) ∧
      ∀ α : ℝ, α*((a.D+4:ℕ):ℝ) < a.e a.m →
        ∀ᶠ N : ℕ in atTop, (N:ℝ)^α ≤ ((Erdos749.box A N).card : ℝ) := by
  apply geometric_growth (L := a.beginAt) (by omega) h.tall
  intro N
  obtain ⟨R,X,hX⟩ := h.run N
  refine ⟨seq (a.state N) R X, cap hX (Nat.mul_le_mul_left _ h.diagonal),?_⟩
  intro k hk hk'
  simpa only [Nat.sub_zero,radixFor,← pow_mul] using
    prefix_size hX (k := k) ⟨hk,hk'⟩

end Tower

end Erdos749.Cascade
