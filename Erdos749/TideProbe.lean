import Erdos749.TideCompare

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise ComplexConjugate
noncomputable section
namespace Erdos749.Tide

variable {a b d i j k l m n N M P D L T K C : ℕ} {A : Set ℕ} {c u v : ℝ}
/-! A calibrated probe may be entirely different from the set
being tested. The error concerns ordinary missing targets of its
sumset, without multiplicities. -/

variable {B ε : ℝ} {Y : Set ℕ}

def Catches (A Y : Set ℕ) (ε : ℝ) :=
  ∀ᶠ N in atTop, ((gap A Y N).card : ℝ) ≤ ε*N

def Trial (A : Set ℕ) (G : ℕ → ℕ) (ε : ℝ) (D : ℕ) :=
  ∃ᶠ N in atTop, ∃ Y : Set ℕ, Grove.peak Y N ≤ D*(G N+1) ∧
    ∀ M, G N^2/4 ≤ M → 2*M ≤ N → ((gap A Y M).card : ℝ) ≤ ε*M

theorem catches (h : 1-ε < (Y+Y).lowerDensity) (A : Set ℕ) : Catches A Y ε := by
  filter_upwards [density_margin h] with n hn
  have he : preCount (Y+Y) n + (dark Y n).card = (n : ℝ) := by
    unfold preCount box dark
    exact_mod_cast (card_filter_add_card_filter_not (s:=range n) fun x => x ∈ Y+Y).trans
      (card_range _)
  have hh : gap A Y n ⊆ dark Y n := by
    intro x hx
    obtain ⟨hl,_,hy⟩ := mem_box.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr hl,hy⟩
  exact (Nat.cast_le.mpr (card_le_card hh)).trans (by nlinarith)

theorem Catches.trial {G : ℕ → ℕ} (h : Catches A Y ε) (hg : Grove.Rate G)
    (hy : ∀ t, sumRep Y t ≤ C) : Trial A G ε C := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp h
  apply Eventually.frequently
  filter_upwards [hg.grows.eventually (eventually_ge_atTop (4*T))] with N hN
  change 4*T ≤ G N at hN
  have : 4*T ≤ (G N)^2 := by nlinarith
  exact ⟨Y,Grove.peak_le.mpr fun t _ => (hy t).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),fun M hM _ => ht M (by omega)⟩

theorem Trial.follows {G : ℕ → ℕ} (hg : Grove.Rate G) (hk : 0 < k)
    (he : Light A B) (hc : 0 < c) (hb : 0 < B)
    (h : Trial A G (c^2 / ((4*(k : ℝ))^2*B)) D) : Follows G k D A c := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp (he.and (eventually_gt_atTop 0))
  apply (h.and_eventually (hg.grows.eventually (eventually_ge_atTop (4*T)))).mono
  rintro N ⟨⟨Y,hy,hM⟩,hN⟩
  change 4*T ≤ G N at hN
  have : 4*T ≤ (G N)^2 := by nlinarith
  refine ⟨Y,hy,?_⟩
  intro M hm hl
  obtain ⟨hE,hp⟩ := ht M (by omega)
  exact gain_gap hc hk hE hp hb (hM M hm hl)

theorem test_iff (hc : 0 < c) (hb : Broad A c) (hB : 0 < B) (he : Light A B)
    (ht : Tight A) : erdos_749 ↔
      ∀ G, Grove.Rate G → ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, Trial A G ε D := by
  constructor
  · intro h G hg ε hε
    obtain ⟨Y,hd,hy⟩ := h (ε/2) (half_pos hε)
    obtain ⟨C,hC⟩ := FiniteTest.bounded_iff.mp hy
    exact ⟨C,(catches (show 1-ε < (Y+Y).lowerDensity by linarith) A).trial hg hC⟩
  intro h
  apply bootstrap
  intro G hg k hk
  have hk' : 0 < k := by omega
  obtain ⟨D,hD⟩ := h G hg (c^2 / ((4*(k : ℝ))^2*B)) (by positivity)
  exact ⟨A,c,B,D,hc,hb,he,hD.follows hg hk' he hc hB,ht _ (by unfold licence; positivity)⟩

theorem probe_iff (hc : 0 < c) (hb : Broad A c) (hB : 0 < B) (he : Light A B)
    (ht : Tight A) : erdos_749 ↔ ∀ ε : ℝ, 0 < ε →
      ∃ (Y : Set ℕ) (C : ℕ), (∀ t, sumRep Y t ≤ C) ∧ Catches A Y ε := by
  constructor
  · intro h ε hε
    obtain ⟨Y,hd,hy⟩ := h (ε/2) (half_pos hε)
    obtain ⟨C,hC⟩ := FiniteTest.bounded_iff.mp hy
    exact ⟨Y,C,hC,catches (by linarith) A⟩
  intro h
  apply (test_iff hc hb hB he ht).mpr
  intro G hg ε hε
  obtain ⟨Y,C,hy,hY⟩ := h ε hε
  exact ⟨C,hY.trial hg hy⟩

end Erdos749.Tide
