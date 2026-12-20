import Erdos749.ClaspPatch

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Clasp

open Mosaic Quint Localize Sextet Zenith Halo
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}
  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c d q : M} {τ : ℝ}
  {e f W G₀ X₀ Y₀ : V} {u v t : ℕ} {ψ : M →ₗ[ℝ] ℝ}


lemma chipset (he : e.card ≤ 2) : ∃ n, Chip n e := by
  rcases Nat.lt_or_eq_of_le he with h|h
  · rcases Nat.lt_or_eq_of_le (show e.card ≤ 1 by omega) with hh|hh
    · have h0 := card_eq_zero.mp (show e.card = 0 by omega)
      exact ⟨0,by simp [Chip,h0]⟩
    obtain ⟨x,rfl⟩ := card_eq_one.mp hh
    exact ⟨x+x,by simp [Chip]⟩
  obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp h
  refine ⟨x+y, fun i hi => ?_⟩
  rcases mem_insert.mp hi with rfl|h
  · simp
  obtain rfl := mem_singleton.mp h
  simp [pair_comm]

lemma held_basis (a : Coin) (e U : V) (hp : Exposure.Polynomial 5 N q) :
    ∃ b, ∀ F ⊆ range N, F ∩ e = U → q F = poly a (free N e) b F := by
  obtain ⟨c,hc⟩ := short_basis a hp
  let f := fun X : V => X \ e
  have hh (X) (hx : X ∈ short N) : f X ∈ free N e := by
    obtain ⟨hs,hd⟩ := short_iff.mp hx
    exact free_iff.mpr ⟨short_iff.mpr ⟨sdiff_subset.trans hs,
      (card_le_card sdiff_subset).trans hd⟩,sdiff_disjoint⟩
  refine ⟨fun Y => ∑ X ∈ short N with f X = Y, c X * wick a (X ∩ e) U, fun F hf hu => ?_⟩
  rw [hc _ hf]
  simp only [Sextet.poly,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [← sum_fiberwise_of_maps_to hh]
  refine sum_congr rfl fun Y _ => ?_
  rw [Finset.sum_mul]
  refine sum_congr rfl fun X hx => ?_
  have hxy := (mem_filter.mp hx).2
  rw [← hxy,← hu,mul_assoc]
  congr 1
  unfold f wick
  rw [← Finset.prod_inter_mul_prod_sdiff X e]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  simp [bit,(mem_inter.mp hi).2]

lemma held_inter (a : Coin) (N) (e : V) (b : M) (F : V) :
    poly a (free N e) b (range N ∩ F) = poly a (free N e) b F := by
  simp only [Sextet.poly,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,wick]
  refine sum_congr rfl fun X hx => ?_
  congr 1
  refine prod_congr rfl fun i hi => ?_
  simp [bit,(short_iff.mp (free_iff.mp hx).1).1 hi]

lemma forget {e f : V} (he : e ⊆ f) (N) (a : Coin) (b : M) :
    ∃ c, poly a (free N f) b = poly a (free N e) c ∧
          norm2 a (free N f) b = norm2 a (free N e) c := by
  have hh : free N f ⊆ free N e := fun _ hx =>
    free_iff.mpr ⟨(free_iff.mp hx).1,(free_iff.mp hx).2.mono_right he⟩
  obtain ⟨h1,h2⟩ := mask_eq hh a b
  exact ⟨mask (free N f) b,h1.symm,h2.symm⟩

end Erdos749.Moment.Clasp
