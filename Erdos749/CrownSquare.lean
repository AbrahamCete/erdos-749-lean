import Erdos749.CrownLaw

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Crown

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


lemma patch_wick (a : Coin) (S) (hc : X.card ≤ 12) :
    patch a S (wick a X) = patch a S (Marked.test X) := by
  rw [wick_read,map_sum,sum_eq_single_of_mem X (mem_powerset.mpr (subset_refl _))]
  · rw [map_smul,smul_eq_mul,← two_mul,pow_mul,sdiff_self]
    norm_num [wt]
  intro Y hy hn
  have hh := mem_powerset.mp hy
  have he := (card_lt_card ⟨hh,fun hu => hn (Subset.antisymm hh hu)⟩).trans_le hc
  rw [map_smul,patch_small a S he,smul_zero]

lemma patch_entry (a : Coin) (hx : X ∈ six N) (hy : Y ∈ six N) :
    patch a (range N) (wick a X * wick a Y) = stitch a X Y := by
  obtain ⟨hs,h1⟩ := small_iff.mp hx
  obtain ⟨ht,h2⟩ := small_iff.mp hy
  have hh := both hx hy
  rw [wick_mul,map_sum]
  by_cases hc : (X ∪ Y).card < 12
  · have hu : ¬ (clear X Y ∧ X.card = 6 ∧ Y.card = 6) := fun h =>
      (by rw [card_union_of_disjoint h.1.1,h.2.1,h.2.2] at hc;omega)
    rw [stitch,ite_eq_right hu]
    refine sum_eq_zero fun D _ => ?_
    have he := (card_le_card (sdiff_subset (s := X ∪ Y) (t := D))).trans_lt hc
    rw [map_smul,patch_wick a _ he.le,patch_small a _ he,smul_zero]
  have hw : (X ∪ Y).card = 12 := by omega
  have hg := card_union_add_card_inter X Y
  have he : shared X Y = ∅ := card_eq_zero.mp (by unfold shared; omega)
  have hd : Disjoint X Y := disjoint_iff_inter_eq_empty.mpr he
  rw [he,powerset_empty,sum_singleton,sdiff_empty,map_smul,smul_eq_mul,
    patch_wick a _ hh,patch_last a (union_subset hs ht) hw,stitch]
  have h3 : X.card = 6 := by omega
  have h4 : Y.card = 6 := by omega
  simp [clear,h3,h4,hd,bargain,blank,taper,wt]

lemma repair (a : Coin) (N : ℕ) (b : M) :
    patch a (range N) (poly a (six N) b ^ 2) = increase a N b := by
  rw [sq,Sextet.poly,Finset.sum_mul,map_sum,increase]
  refine sum_congr rfl fun X hx => ?_
  rw [Finset.mul_sum,map_sum]
  refine sum_congr rfl fun Y hy => ?_
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,map_smul,smul_eq_mul,patch_entry a hx hy]

theorem Reserve.square (h : Reserve a N R δ σ ρ K Ω τ) (b : M) :
    2*τ*norm2 a (six N) b ≤ law a R τ (range N) (poly a (six N) b ^ 2) := by
  rw [law_eval,repair]
  exact h.coercive b

/-- Global positivity on squares of degree-six polynomials with the same
parameters for all horizons; no bound on Ω is needed. -/
theorem square_six (h : Reserve a N R δ σ ρ K Ω τ) {P : M}
    (hp : Exposure.Polynomial 6 N P) : 0 ≤ law a R τ (range N) (P^2) := by
  obtain ⟨b,hb⟩ := basis a hp
  have he : law a R τ (range N) (P^2) = law a R τ (range N) (poly a (six N) b ^ 2) :=
    domain a (fun F hF _ => by simp only [Pi.pow_apply,hb _ hF])
  rw [he]
  exact (mul_nonneg (mul_nonneg (by norm_num) h.frame.pos.le) (norm2_nn a _ _)).trans (h.square b)

end Erdos749.Moment.Crown
