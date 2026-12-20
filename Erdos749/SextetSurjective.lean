import Erdos749.SextetTransform

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Sextet

open Mosaic Quint Localize
variable {P X Y Z D A B U S T F J : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {b c : M} {τ : ℝ}

def lift (C : Finset V) (b : ↥C → ℝ) : M :=
  fun X => if h : X ∈ C then b ⟨X,h⟩ else 0

def transform (a : Coin) (C : Finset V) : (↥C → ℝ) →ₗ[ℝ] (↥C → ℝ) where
  toFun := fun b Z => change a C (lift C b) Z.1
  map_add' := by
    intro b c
    ext Z
    simp only [Pi.add_apply,change,← sum_add_distrib]
    refine sum_congr rfl fun X hx => ?_
    have hX := (above_iff.mp hx).1
    simp [lift,hX,mul_add]
  map_smul' := by
    intro t b
    ext Z
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,change,mul_sum]
    refine sum_congr rfl fun X hx => ?_
    have hX := (above_iff.mp hx).1
    simp [lift,hX,mul_left_comm]

lemma change_injective (a : Coin) (h : ∀ X ∈ C, change a C b X = change a C c X) :
    ∀ X ∈ C, b X = c X := by
  by_contra! hne
  obtain ⟨X,hx,hbc⟩ := hne
  obtain ⟨Z,hz,hh⟩ := exists_max_image (C.filter (fun Y => b Y ≠ c Y))
    Finset.card (show (C.filter (fun Y => b Y ≠ c Y)).Nonempty from
      ⟨X,mem_filter.mpr ⟨hx,hbc⟩⟩)
  obtain ⟨hZ,hd⟩ := mem_filter.mp hz
  have he : Z ∈ above C Z := above_iff.mpr ⟨hZ,subset_refl _⟩
  have hu := h Z hZ
  rw [change,change,← sum_erase_add _ _ he,← sum_erase_add _ (fun Y =>
    wt a (Y \ Z) * c Y) he,show wt a (Z \ Z) = 1 by simp [wt],one_mul,one_mul] at hu
  have hm : (∑ Y ∈ (above C Z).erase Z, wt a (Y \ Z) * b Y) =
      ∑ Y ∈ (above C Z).erase Z, wt a (Y \ Z) * c Y := by
    refine sum_congr rfl fun Y hy => ?_
    obtain ⟨hn,hy⟩ := mem_erase.mp hy
    obtain ⟨hY,hs⟩ := above_iff.mp hy
    have hc : b Y = c Y := by
      by_contra ht
      exact (not_lt_of_ge (hh Y (mem_filter.mpr ⟨hY,ht⟩)))
        (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,Ne.symm hn⟩))
    rw [hc]
  rw [hm] at hu
  exact hd (add_left_cancel hu)

theorem onto (a : Coin) (C : Finset V) (c : M) :
    ∃ b : M, ∀ X ∈ C, change a C b X = c X := by
  have hi : Function.Injective (transform a C) := by
    intro b d hh
    have he (X) (hx : X ∈ C) : change a C (lift C b) X = change a C (lift C d) X :=
      congrFun hh ⟨X,hx⟩
    ext X
    simpa [lift,X.2] using change_injective a he X.1 X.2
  obtain ⟨b,hb⟩ := LinearMap.injective_iff_surjective.mp hi (fun X => c X.1)
  exact ⟨lift C b, fun X hx => congrFun hb ⟨X,hx⟩⟩

lemma restrict (a : Coin) (he : ∀ X ∈ C, b X = c X) :
    poly a C b = poly a C c ∧ norm2 a C b = norm2 a C c :=
  ⟨sum_congr rfl fun X hx => by rw [he X hx],sum_congr rfl fun X hx => by rw [he X hx]⟩

end Erdos749.Moment.Sextet
