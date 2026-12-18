import Erdos749.AmpBoth

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Amp

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {K t J : ℕ} {V : Finset ℕ} {f : ℕ → ℕ}

open Packets.Clusters

lemma parameters (ε : ℝ) :
    ∃ K J : ℕ, J^4 = K+6 ∧ 3082 ≤ K+6 ∧ 1541/ε ≤ (K:ℝ)+6 := by
  let J := ⌈1541/ε⌉₊+3082
  have hp := Nat.le_self_pow (by decide : 4 ≠ 0) J
  have ht : 3082 ≤ J^4 := (Nat.le_add_left _ _).trans hp
  have hj : J^4 = J^4-6+6 := by omega
  refine ⟨J^4-6,J,hj,ht.trans_eq hj,(Nat.le_ceil _).trans ?_⟩
  exact_mod_cast (show ⌈1541/ε⌉₊ ≤ J^4-6+6 from
    (Nat.le_add_right _ _).trans (hp.trans_eq hj))

/-- Near-full upper densities for both players with matching fourth-root
exponents, but zero lower densities. -/
theorem peaks {h : ℕ} (hh : 0 < h) {ε : ℝ} (he : 0 < ε) (φ : ℕ → ℕ) :
    ∃ (D B : Set ℕ) (c b K : ℕ) (g : ℕ → ℕ), Fourth.calendar g ∧
      (∀ n, sumRep D n ≤ c ∧ sumRep B n ≤ c) ∧
      (1-ε ≤ (D+D).upperDensity) ∧ (1-ε ≤ (B+B).upperDensity) ∧
      (D+D).lowerDensity = 0 ∧ (B+B).lowerDensity = 0 ∧
      (∃ᶠ X in atTop, ∀ i < h, 1-ε ≤ (D+D).partialDensity Set.univ (X*slowRatio X^i)) ∧
      (∀ i, 1-ε ≤ (B+B).partialDensity Set.univ (g i^4)) ∧
      Flag.universal D φ ∧ sharp_on D K g ∧ paired D B b K g := by
  obtain ⟨K,J,hj,hk,hu⟩ := parameters ε
  have hz : (1541:ℝ)/(K+6) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ he).mp hu]
  have hw : (372:ℝ)/(K+6) ≤ ε := (div_le_div_of_nonneg_right
    (by norm_num : (372:ℝ) ≤ 1541) (by positivity)).trans hz
  let b := 144*(64*K+20)*(2*h+4)+48
  have hb : b ≤ 4*b^2 := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (by omega)
  obtain ⟨f,hf⟩ := exists_plan K
  obtain ⟨D,B,hd,ht,h₀,hu,hs,hB⟩ := both hh hf hj hk hb φ
  have ha := ht.mono fun _ hx i hi => (sub_le_sub_left hw 1).trans (hx i hi)
  have ha' (i) := (sub_le_sub_left hz 1).trans (hB.2.2.2.2.1 i)
  have hc := hf.calendar hj
  refine ⟨D,B,b+(64*K+40),b,K,clock J f,hc,fun n => ⟨(hd n).trans (Nat.le_add_right _ _),
    (hB.1 n).trans (Nat.le_add_left _ _)⟩,?_,?_,h₀,hB.2.2.2.1,ha,ha',hu,hs,hB⟩
  · have hl : ∃ᶠ X in atTop, 1-ε ≤ (D+D).partialDensity Set.univ X :=
      ha.mono fun X hx => by simpa using hx 0 hh
    apply le_limsup_of_le
      (isBoundedUnder_of_eventually_le (Eventually.of_forall (partial_le_one (D+D))))
    intro z h
    obtain ⟨_,h₁,h₂⟩ := (hl.and_eventually h).exists
    exact h₁.trans h₂
  · exact upper_along (M := fun i => clock J f i^4)
      (fun i j hij => Nat.pow_lt_pow_left (hc.strict hij) (by decide)) ha'

end Erdos749.Trap.Amp
