import Erdos749.TideShadow

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise ComplexConjugate
noncomputable section
namespace Erdos749.Tide

variable {a b d i j k l m n N M P D L T K C : ℕ} {A : Set ℕ} {c u v : ℝ}
/-! A single rate would have to work against all broad sources,
even when they are not themselves capped. A different proxy is
allowed at each horizon. -/

variable {B : ℝ} {G : ℕ → ℕ}

def Follows (G : ℕ → ℕ) (k D : ℕ) (A : Set ℕ) (c : ℝ) :=
  ∃ᶠ N in atTop, ∃ Y : Set ℕ, Grove.peak Y N ≤ D*(G N+1) ∧
    ∀ M, G N^2/4 ≤ M → 2*M ≤ N → 4*(k : ℝ)*breach A Y M ≤ c*M

theorem follows_self (hc : 0 ≤ c) (h : ∃ᶠ N in atTop, Grove.peak A N ≤ D*(G N+1)) :
    Follows G k D A c := by
  exact h.mono fun N hN => ⟨A,hN,fun M _ _ => by simp [mul_nonneg hc]⟩

theorem reverse (hn : ¬ erdos_749) :
    ∃ k ≥ 2, Grove.Rate (Grove.pace k) ∧
      ∀ (A : Set ℕ) (c B : ℝ) (D : ℕ), 0 < c → Broad A c → Light A B →
      Follows (Grove.pace k) k D A c →
        ∀ d : ℕ, 0 < d → ∃ᶠ N in atTop, licence c k * N^2 < signal A d N := by
  obtain ⟨k,hk,hg⟩ := Grove.divergent_iff.mp hn
  have hr := Grove.rate hk hg
  refine ⟨k,hk,hr,?_⟩
  intro A c B D hc hb he hF d hd
  by_contra hh
  have hq : Quiet A (licence c k) :=
    ⟨d,hd,(not_frequently.mp hh).mono fun _ ht => le_of_not_gt ht⟩
  obtain ⟨N,⟨Y,hy,hM⟩,hN⟩ := (hF.and_eventually (eviction hc hb he hk hr hq D)).exists
  obtain ⟨M,hl,hu,hm⟩ := hN Y hy
  exact hm.not_ge (hM M hl hu)

theorem bootstrap (h : ∀ G, Grove.Rate G → ∀ k ≥ 2,
    ∃ (A : Set ℕ) (c B : ℝ) (D : ℕ), 0 < c ∧ Broad A c ∧ Light A B ∧
      Follows G k D A c ∧ Quiet A (licence c k)) : erdos_749 := by
  by_contra hn
  obtain ⟨k,hk,hr,hf⟩ := reverse hn
  obtain ⟨A,c,B,D,hc,hb,he,hF,d,hd,hs⟩ := h _ hr k hk
  obtain ⟨_,hl,hu⟩ := ((hf A c B D hc hb he hF d hd).and_eventually hs).exists
  exact hl.not_ge hu

theorem coherent (hc : 0 < c) (hb : Broad A c)
    (ht : Tight A) (hm : ∀ t, sumRep A t ≤ C) : erdos_749 := by
  intro ε hε
  obtain ⟨L,hL,h⟩ := amplify hb (light hm) hc hε (ht _ (by positivity))
  exact ⟨raise A L,h.le,FiniteTest.bounded_iff.mpr ⟨16*L*C,price hL hm⟩⟩

theorem escape (hn : ¬ erdos_749) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (A : Set ℕ) (c : ℝ) (C : ℕ), 0 < c →
      Broad A c → (∀ t, sumRep A t ≤ C) →
      ∀ d : ℕ, 0 < d → ∃ᶠ N in atTop, δ*c^2*N^2 < signal A d N := by
  obtain ⟨k,hk,_,hf⟩ := reverse hn
  have hp : 0 < k := by omega
  refine ⟨1/(16*(k : ℝ)),by positivity,?_⟩
  intro A c C hc hb hm d hd
  have hu : Follows (Grove.pace k) k C A c := follows_self hc.le
    (Eventually.of_forall fun N => Grove.peak_le.mpr fun t _ =>
      (hm t).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).frequently
  rw [show 1/(16*(k : ℝ))*c^2 = licence c k by unfold licence; ring]
  exact hf A c _ C hc hb (light hm) hu d hd

end Erdos749.Tide
