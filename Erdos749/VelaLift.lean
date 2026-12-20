import Erdos749.VelaModel

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Vela

open Mosaic Quint Localize Sextet Zenith Halo
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}
  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c d q : M} {τ : ℝ}
  {e f W G₀ X₀ Y₀ : V} {u v t : ℕ} {ψ : M →ₗ[ℝ] ℝ}

  {μ β : ℝ}
  {w : Draw}

lemma bass (t : ℕ → ℝ) (hx : X ⊆ w.S) (hy : Y ⊆ w.S) (h1 : X.card ≤ 2) (h2 : Y.card ≤ 2) :
    Trace.lead t w (feature X) (feature Y) =
      weight w (X ∪ Y) * (t (X.card+Y.card) * weight w (X ∩ Y)) := by
  rw [Trace.lead,first (w:=w),first (w:=w),one_mean hx,two_mean hx,one_mean hy,two_mean hy]
  have hw : weight w (X ∪ Y)*weight w (X ∩ Y) = weight w X * weight w Y := prod_union_inter
  rw [mul_left_comm _ (t _),hw]
  interval_cases hx' : X.card <;> interval_cases hy' : Y.card <;>
    simp [cube] <;> ring

lemma echo_at (t : ℕ → ℝ) (hx : X ⊆ w.S) (hy : Y ⊆ w.S)
    (h1 : X.card ≤ 2) (h2 : Y.card ≤ 2) (hi : i ∈ X ∩ Y) :
    w.p i * quad (t 1) (t 2) (t 3) ((feature X).p i) ((feature X).freq w i)
        ((feature Y).p i) ((feature Y).freq w i) =
      weight w (X ∪ Y)*(t (X.card+Y.card-1) * weight w ((X ∩ Y).erase i)) := by
  obtain ⟨hi1,hi2⟩ := mem_inter.mp hi
  have hh : 0 < X.card := card_pos.mpr ⟨i,hi1⟩
  have hk : 0 < Y.card := card_pos.mpr ⟨i,hi2⟩
  have hw : w.p i * (weight w (X.erase i)*weight w (Y.erase i)) =
      weight w (X ∪ Y)*weight w ((X ∩ Y).erase i) := by
    have hu : X.erase i ∪ Y.erase i = (X ∪ Y).erase i := by ext; simp; tauto
    have hv : X.erase i ∩ Y.erase i = (X ∩ Y).erase i := by ext; simp; tauto
    unfold weight
    rw [← prod_union_inter,hu,hv,← mul_assoc,mul_prod_erase _ _ (mem_union_left Y hi1)]
  rw [line (w:=w),line (w:=w),pair hx,pair hy,mul_left_comm _ (t _),← hw]
  interval_cases hx' : X.card <;> interval_cases hy' : Y.card <;>
    simp [quad,hi1,hi2] <;> ring

lemma middle (t : ℕ → ℝ) (hx : X ⊆ w.S) (hy : Y ⊆ w.S)
    (h1 : X.card ≤ 2) (h2 : Y.card ≤ 2) :
    Trace.echo t w (feature X) (feature Y) =
      weight w (X ∪ Y) * (t (X.card+Y.card-1) * ∑ i ∈ X ∩ Y, weight w ((X ∩ Y).erase i)) := by
  unfold Trace.echo Draw.avg
  simp only [mul_sum]
  rw [← sum_subset (inter_subset_left.trans hx : X ∩ Y ⊆ w.S)]
  · exact sum_congr rfl fun _ hi => echo_at t hx hy h1 h2 hi
  intro i _ hi
  rw [line (w:=w),line (w:=w),pair hx,pair hy]
  by_cases hh : i ∈ X
  · have hg : i ∉ Y := fun hg => hi (mem_inter.mpr ⟨hh,hg⟩)
    simp [quad,hg]
  simp [quad,hh]

lemma highest (t : ℕ → ℝ) (hx : X ⊆ w.S) (h1 : X.card ≤ 2) (h2 : Y.card ≤ 2) :
    Trace.last t w (feature X) (feature Y) =
      weight w (X ∪ Y) * (if (X ∩ Y).card = 2 then t 2 else 0) := by
  have hm : (X ∩ Y).card = 2 ↔ X = Y ∧ X.card = 2 := by
    refine ⟨fun h => ?_,by rintro ⟨rfl,h⟩;simpa⟩
    have hx : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left (by omega)
    have hy : X ∩ Y = Y := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact ⟨hx.symm.trans hy,by rwa [hx] at h⟩
  rw [Trace.last]
  by_cases he : X = Y
  · subst Y
    have hf (i j) : (feature X).q i j * (feature X).q i j = (feature X).q i j := by
      simp only [feature]; split <;> simp
    simp_rw [hf]
    change t 2/2*w.avg (w.row (feature X).q) = _
    have ht := two_mean hx
    unfold Trace.duo at ht
    rw [union_idempotent,inter_self]
    split <;> split at ht <;> first | contradiction | linarith only [congrArg (fun x : ℝ => t 2 * x) ht]
  have hf (i j) : (feature X).q i j * (feature Y).q i j = 0 := by
    by_cases h : X = {i,j}
    · simp [feature,show Y ≠ {i,j} from fun hg => he (h.trans hg.symm)]
    simp [feature,h]
  simp only [hf,Draw.const,hm,he,false_and,ite_false,mul_zero]

end Erdos749.Moment.Vela
