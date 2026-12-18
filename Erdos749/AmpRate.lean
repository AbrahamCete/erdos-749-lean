import Erdos749.AmpThin

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Amp

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {K t J : ℕ} {V : Finset ℕ} {f : ℕ → ℕ}

/-! The two-sided estimate is for the response cutoff, not for
the target of the mixed convolution. There is only one response B. -/

def paired (D B : Set ℕ) (b K : ℕ) (f : ℕ → ℕ) :=
  (∀ n, sumRep B n ≤ 64*K+40) ∧ coloured B K ∧
  upperLogDensity (B+B) = 0 ∧ (B+B).lowerDensity = 0 ∧
  (∀ i, 1-(1541:ℝ)/(K+6) ≤ (B+B).partialDensity Set.univ (f i^4)) ∧
  (∀ N n : ℕ, mixed D (box B N) n ^ 4 ≤ (2*K*(b+1))^4*N) ∧
  ∃ᶠ i in atTop, ∃ n : ℕ, f i^4 ≤ n ∧ n < Fourth.reach (4*K) (f i) ∧
    f i < 512*(4*K)^2*mixed D (box B (f i^4)) n

theorem attain (hf : plan K f) (hj : J^4 = K+6) (hk : 3082 ≤ K+6)
    (hd : ∀ n : ℕ, sumRep D n ≤ 4*b^2) (hs : sharp_on D K (clock J f)) :
    ∃ B, paired D B b K (clock J f) := by
  obtain ⟨B,hc,hB,he,hu⟩ := upper hf hd
  have hp (i : ℕ) : 1-(1541:ℝ)/(K+6) ≤ (B+B).partialDensity Set.univ (clock J f i^4) := by
    rw [clock,mul_pow,hj]
    exact hu i
  have hm : (1:ℝ)/2 ≤ 1-1541/(K+6) := by
    have hh : (3082:ℝ) ≤ K+6 := by exact_mod_cast hk
    have hl : (1541:ℝ)/(K+6) ≤ 1/2 :=
      (div_le_iff₀ (by positivity : 0 < (K:ℝ)+6)).mpr (by linarith)
    linarith
  refine ⟨B,hc,hB,(zero hB).1,(zero hB).2,hp,he,hs.mono ?_⟩
  intro i hi
  exact hi B (restrict hB (fun _ hx => (mem_box.mp hx).2)) (hm.trans (hp i))

theorem generic_rate (hf : plan K f) (hj : J^4 = K+6) (hk : 3082 ≤ K+6)
    (hc : 4 ≤ c) (hb : c ≤ 4*b^2) :
    ∀ᶠ x in _root_.residual (Space c), sharp_on (sequence x) K (clock J f) ∧
      ∃ B, paired (sequence x) B b K (clock J f) := by
  have hh := generic_lower hc (by omega : 0 < K) (hf.calendar hj)
  exact hh.mono fun x hx => ⟨hx,attain hf hj hk (fun n => (x.property n).trans hb) hx⟩

theorem at_four (hf : plan K f) (hj : J^4 = K+6) (hk : 3082 ≤ K+6) (φ : ℕ → ℕ) :
    ∃ D B, (∀ n, sumRep D n ≤ 4) ∧
      (∃ᶠ X in atTop, (1:ℝ)/8 ≤ (D+D).partialDensity Set.univ X) ∧
      Flag.universal D φ ∧ sharp_on D K (clock J f) ∧ paired D B 1 K (clock J f) := by
  have hh := generic_rate hf hj hk (le_refl 4) (by decide : 4 ≤ 4*1^2)
  obtain ⟨x,⟨hs,B,hB⟩,hp,hu⟩ := (dense_of_mem_residual
    (hh.and (Flag.residual (le_refl 4) φ))).nonempty
  exact ⟨sequence x,B,x.property,hp,hu,hs,hB⟩

end Erdos749.Trap.Amp
