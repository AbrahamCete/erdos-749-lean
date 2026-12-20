import Erdos749.CubicReadout

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Cubic

/-- A single product draw, with late one-fibre laws through degree t.
Membership probabilities tend to zero; the laws need not be consistent
with each other. -/
def Possible (t g : ℕ) := ∃ a : Coin, Tendsto a.p atTop (𝓝 0) ∧
  ∀ᶠ n in atTop, Matches a t g n

lemma coin_zero : Tendsto coin.p atTop (𝓝 0) := by
  refine squeeze_zero coin.pos p_le ?_
  simpa only [mul_zero] using central_zero.const_mul 50

lemma nine_possible : Possible 3 4 := ⟨coin,coin_zero,nine⟩

lemma Matches.relax {a : Coin} {n t g t' g' : ℕ} (h : Matches a t g n)
    (ht : t' ≤ t) (hg : g ≤ g') : Matches a t' g' n := by
  obtain ⟨s,u,hu,he⟩ := h
  exact ⟨s,u,fun i hi => ⟨(hu i hi).1,(hu i hi).2.1.trans hg,(hu i hi).2.2⟩,
    fun j hj => he j (hj.trans ht)⟩

theorem Possible.relax {t g t' g' : ℕ} (h : Possible t g) (ht : t' ≤ t)
    (hg : g ≤ g') : Possible t' g' := by
  obtain ⟨a,ha,he⟩ := h
  exact ⟨a,ha,he.mono fun _ hn => hn.relax ht hg⟩

/-- Arbitrary signed coefficients can vary without any size restriction.
If every single-target score is nonnegative on the allowed counts,
some actual set has nonnegative *total* score. Its individual counts need
not be allowed. -/
theorem Possible.no_separation {t g : ℕ} (h : Possible t g) :
    ∃ B, ∀ (m : ℕ) (T : Finset ℕ) (s : ℕ → Finset Key) (c : ℕ → Key → ℝ),
      (∀ n ∈ T, B ≤ n ∧ n < m) →
      (∀ n ∈ T, ∀ k ∈ s n, k.2 ≤ t) →
      (∀ n ∈ T, ∀ r, 2 ≤ r → r ≤ 2*g+1 → 0 ≤ score (s n) (c n) r) →
      ∃ F ⊆ range m, 0 ≤ ∑ n ∈ T, score (s n) (c n) (sumRep (F : Set ℕ) n) := by
  obtain ⟨a,_,he⟩ := h
  obtain ⟨B,hB⟩ := eventually_atTop.1 he
  refine ⟨B,fun m T s c hT ht hp => ?_⟩
  obtain ⟨F,hF,hh⟩ := a.maximizer (range m) fun F =>
    ∑ n ∈ T, score (s n) (c n) (sumRep (F : Set ℕ) n)
  rw [Coin.sum] at hh
  exact ⟨F,hF,(sum_nonneg fun n hn =>
    (hB n (hT n hn).1).nonneg (hT n hn).2 (ht n hn) (hp n hn)).trans hh⟩

theorem cap_nine :
    ∃ B, ∀ (m : ℕ) (T : Finset ℕ) (s : ℕ → Finset Key) (c : ℕ → Key → ℝ),
      (∀ n ∈ T, B ≤ n ∧ n < m) →
      (∀ n ∈ T, ∀ k ∈ s n, k.2 ≤ 3) →
      (∀ n ∈ T, ∀ r, 2 ≤ r → r ≤ 9 → 0 ≤ score (s n) (c n) r) →
      ∃ F ⊆ range m, 0 ≤ ∑ n ∈ T, score (s n) (c n) (sumRep (F : Set ℕ) n) :=
  nine_possible.no_separation

end Erdos749.Moment.Cubic
