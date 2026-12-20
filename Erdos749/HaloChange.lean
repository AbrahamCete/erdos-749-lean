import Erdos749.HaloAtom

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Halo

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}
  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c d q : M} {τ : ℝ}
  {e f W G₀ X₀ Y₀ : V} {u v t : ℕ} {ψ : M →ₗ[ℝ] ℝ}

lemma transport_part (h : Rates a N ρ K) (hu : U ∈ six N) (hs : C ⊆ mini N m U)
    (hg : G ⊆ short N) (he : ρ = τ ∧ Disjoint G (mini N m U) ∨ τ = 1) (b : M) :
    norm2 a G (change a C b) ≤ τ*K^7*norm2 a C b := by
  have hh : change a C b = change a (block N m U) (mask C b) := by
    funext Z
    unfold change
    have hs : above C Z ⊆ above (block N m U) Z := by
      intro X hx
      obtain ⟨hx,hz⟩ := above_iff.mp hx
      exact above_iff.mpr ⟨mini_block _ _ _ (hs hx),hz⟩
    refine Eq.trans ?_ (sum_subset hs ?_)
    · refine sum_congr rfl fun X hx => ?_
      rw [mask,ite_eq_left (above_iff.mp hx).1]
    intro X hx hn
    rw [mask,ite_eq_right (fun hc => hn (above_iff.mpr ⟨hc,(above_iff.mp hx).2⟩)),mul_zero]
  have h' : ρ = τ ∧ Disjoint G (block N m U) ∨ τ = 1 := by
    rcases he with ⟨h0,h1⟩ | he
    · exact Or.inl ⟨h0,disjoint_left.mpr fun _ hx hy => disjoint_left.mp h1 hx
        (mini_iff.mpr ⟨hg hx,(block_iff.mp hy).2⟩)⟩
    exact Or.inr he
  rw [hh,← (mask_eq (hs.trans (mini_block N m U)) a b).2]
  exact h.transport hu (hg.trans (short_sub _)) h' _

lemma transport_mini (h : Rates a N ρ K) (hu : U ∈ six N)
    (hg : G ⊆ short N) (he : ρ = τ ∧ Disjoint G (mini N m U) ∨ τ = 1) (b : M) :
    norm2 a G (change a (mini N m U) b) ≤ τ*K^7*norm2 a (mini N m U) b :=
  transport_part h hu (subset_refl _) hg he b

lemma to_short (a : Coin) (hc : C ⊆ short N) (b : M) :
    Sextet.raw C b = poly a (short N) (change a C b) := by
  rw [centred a (hc.trans (short_sub _))]
  refine Eq.symm (sum_subset (short_sub N) ?_)
  intro X hx hn
  have he : above C X = ∅ := by
    apply eq_empty_of_forall_notMem
    intro Y hy
    obtain ⟨hy,hxy⟩ := above_iff.mp hy
    exact hn (short_iff.mpr ⟨(small_iff.mp hx).1,
      (card_le_card hxy).trans (short_iff.mp (hc hy)).2⟩)
  simp [change,he]

lemma short_split (a : Coin) (hc : C ⊆ short N) (b : M) :
    Sextet.raw C b = poly a C (change a C b) + poly a (short N \ C) (change a C b) := by
  rw [to_short a hc,add_comm]
  exact (sum_sdiff hc).symm

lemma short_basis (a : Coin) (hp : Exposure.Polynomial 5 N q) :
    ∃ b, ∀ F ⊆ range N, q F = poly a (short N) b F := by
  obtain ⟨d,h⟩ := hp
  refine ⟨change a (short N) d, fun F hF => ?_⟩
  rw [h _ hF,← to_short a (subset_refl _),Sextet.raw]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

lemma modest {H B : ℝ} (ht : 0 < τ) (hk : 0 < K) {A : ℝ}
    (hh : 2*τ*|H| ≤ K^7 * norm2 a C b + τ^2 * (K^7 * norm2 a G c))
    (hb : norm2 a C b ≤ τ^2*A^7*B) (hd : norm2 a G c ≤ A^7*B) :
    H ≤ τ*K^7*A^7*B := by
  apply (le_abs_self _).trans
  apply le_of_mul_le_mul_left _ (show 0 < 2*τ by positivity)
  refine hh.trans ((add_le_add (mul_le_mul_of_nonneg_left hb (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd
      (by positivity)) (by positivity))).trans ?_)
  exact le_of_eq (by ring)

end Erdos749.Moment.Halo
