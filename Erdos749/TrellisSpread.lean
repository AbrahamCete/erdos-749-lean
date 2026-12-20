import Erdos749.TrellisCost

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis

open scoped BigOperators
open Submodule Module Function
variable {K V W U : Type} {p : ℕ} {A B : Finset (Finset V)}

set_option exponentiation.threshold 16384

structure Lists (p : ℕ) (A B : Finset (Finset V)) : Prop where
  ordinary : A.card ≤ p^200
  small : B.card ≤ p^15000
  regular : ∀ s ∈ A, s.card ≤ p^2501
  rare : ∀ s ∈ B, s.card ≤ p^2470

lemma Lists.size (h : Lists p A B) (hp : 1 ≤ p) {s : Finset V}
    (hs : s ∈ A ∪ B) : s.card ≤ p^2501 := by
  rcases mem_union.mp hs with ha|hb
  · exact h.regular _ ha
  · exact (h.rare _ hb).trans (Nat.pow_le_pow_right hp (by decide))

lemma Lists.total (h : Lists p A B) (hp : 2 ≤ p) : (A ∪ B).card ≤ p^15001 := by
  have hp1 := le_trans (by decide : 1 ≤ 2) hp
  refine (card_union_le _ _).trans ((Nat.add_le_add (h.ordinary.trans
    (Nat.pow_le_pow_right hp1 (by decide : 200 ≤ 15000))) h.small).trans ?_)
  rw [← two_mul, show 15001 = 15000+1 from rfl, pow_succ' p 15000]
  exact Nat.mul_le_mul_right _ hp

variable {Ω : Type} [Fintype Ω]

lemma Lists.cost (h : Lists p A B) (hp : 1 ≤ p) (P : Finset V → Ω → Prop)
    (he : ∀ s ∈ A ∪ B, Safe (P s) (1 / (p : ℝ)^15001)) :
    Safe (fun w => ∀ s ∈ A ∪ B, P s w) (1/(p : ℝ) + 1/(p : ℝ)) := by
  have hA := safe_family hp A (h.ordinary.trans
    (Nat.pow_le_pow_right hp (by decide : 200 ≤ 15000))) P
    (fun s hs => he s (mem_union_left _ hs))
  have hB := safe_family hp B h.small P (fun s hs => he s (mem_union_right _ hs))
  exact (hA.both hB).mono fun _ hh _ hs => (mem_union.mp hs).elim (hh.1 _) (hh.2 _)

variable [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]

structure Spread (K : Type) [Field K] [Module K V] (p : ℕ)
    (s : Finset V) (f : V → W) (g : V → U) : Prop where
  first : Prefix p s f
  row : ∀ z, (cell s f z).card ≤ p^1060
  last : ∀ z, finrank K (span K (cell s g z : Set V)) ≤ 1125

/-- A common coordinate system for all tests. The linear map is chosen
before any translates, including the stationary phases, are known. -/
theorem spread [Fintype K] [Fintype V] [Fintype W] [Fintype U]
    [FiniteDimensional K V] (hp : 9 ≤ p) (hK : Fintype.card K = p)
    (L : V →ₗ[K] W) (hL : Surjective L) (hw : Fintype.card W = p^1500)
    (J : V →ₗ[K] U) (hJ : Surjective J) (hu : Fintype.card U = p^2750)
    (h : Lists p A B) :
    ∃ G : V ≃ₗ[K] V, ∀ s ∈ A ∪ B, Spread K p s (L ∘ G) (J ∘ G) := by
  let : Fintype (V →ₗ[K] V) := Fintype.ofInjective
    (fun G : V →ₗ[K] V => (G : V → V)) DFunLike.coe_injective
  have hp1 := le_trans (by decide : 1 ≤ 9) hp
  have hp2 := le_trans (by decide : 2 ≤ 9) hp
  have h₁ := safe_family hp1 A h.ordinary
    (fun s (G : V →ₗ[K] V) => Prefix p s (L ∘ G))
    (fun s hs => prefix_cost hp1 L hL hw (h.regular _ hs))
  have h₂ := safe_family hp1 B h.small
    (fun s (G : V →ₗ[K] V) => Prefix p s (L ∘ G))
    (fun s hs => prefix_rare_cost hp2 hK L hL hw (h.rare _ hs))
  have h₃ := h.cost hp1
    (fun s (G : V →ₗ[K] V) => ∀ z, (cell s (L ∘ G) z).card ≤ p^1060)
    (fun s hs => cell_cost hp2 hK L hL hw (h.size hp1 hs) (by decide) (by decide))
  have h₄ := h.cost hp1
    (fun s (G : V →ₗ[K] V) => ∀ z, finrank K (span K
      (cell s (J ∘ G) z : Set V)) ≤ 1125)
    (fun s hs => rank_cost hp1 J hJ hu (h.size hp1 hs))
  have hh := safe_invertible (K := K) (V := V)
  rw [hK] at hh
  have hc : (9 : ℝ) ≤ p := by exact_mod_cast hp
  obtain ⟨G, hg, ⟨ha,hb⟩, hr, ht⟩ :=
    (hh.both ((h₁.both h₂).both (h₃.both h₄))).choose (by
      have : (0 : ℝ) < p := by linarith
      field_simp
      linarith)
  refine ⟨LinearEquiv.ofBijective G ⟨hg, Finite.injective_iff_surjective.mp hg⟩, ?_⟩
  intro s hs
  exact ⟨(mem_union.mp hs).elim (ha _) (hb _), hr s hs, ht s hs⟩

end Erdos749.Trellis
