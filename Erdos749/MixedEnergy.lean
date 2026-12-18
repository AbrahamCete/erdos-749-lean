import Erdos749.MaskBudget
import Erdos749.DigitMass
import Erdos749.Ways

open Finset Real Erdos749.Packets Erdos749.Janson
open scoped Classical
noncomputable section
namespace Erdos749.Mixed

/-!
A pair of target values has the same displacement as any matched pair
of letters. First and second moments of the displacement counts suffice.
-/

open Erdos749.Width

variable {M k s q b : ℕ} {F : Finset ℕ}

lemma delta_le (F : Finset ℕ) (d : ℤ) : delta F d ≤ F.card := by
  unfold delta countAt
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro p hp
    exact (mem_product.mp (mem_filter.mp hp).1).1
  · intro p hp r hr h
    have := (mem_filter.mp hp).2
    have := (mem_filter.mp hr).2
    unfold gap at *
    exact Prod.ext h (by omega)

lemma off_delta (F : Finset ℕ) {d : ℤ} (h : d ∉ diffs F) : delta F d = 0 := by
  have he : (pairs F).filter (fun p => gap p = d) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    exact h (mem_image.mpr ⟨p,mem_filter.mp hp⟩)
  simp [delta,countAt,he]

lemma delta_sum (F : Finset ℕ) : ∑ d ∈ diffs F, delta F d = (F.card : ℝ)^2 := by
  have he := group_count (S := pairs F) (f := gap) (T := diffs F)
    (fun p hp => mem_image_of_mem gap hp) (fun _ => 1)
  simpa [delta,pairs,sq] using he.symm

def drift (n m : Fin M) : ℤ := n.val - (m.val : ℤ)

lemma across (F : Finset ℕ) (f : ℝ → ℝ) (hz : f 0 = 0) (hn : ∀ x, 0 ≤ x → 0 ≤ f x) :
    (∑ n : Fin M, ∑ m, f (delta F (drift n m))) ≤
      M * (∑ d ∈ diffs F, f (delta F d)) := by
  have hs : ∀ n : Fin M, (∑ m, f (delta F (drift n m))) ≤
      ∑ d ∈ diffs F, f (delta F d) := by
    intro n
    let T := univ.image (drift n)
    have hi : Function.Injective (drift n) := by
      intro a b h
      unfold drift at h
      exact Fin.ext (by omega)
    rw [← sum_image (f := fun z => f (delta F z)) hi.injOn]
    have he : (∑ d ∈ diffs F, f (delta F d)) =
        ∑ d ∈ diffs F ∪ T, f (delta F d) :=
      sum_subset subset_union_left (fun d _ hd => by rw [off_delta F hd,hz])
    rw [he]
    exact sum_le_sum_of_subset_of_nonneg subset_union_right (fun d _ _ => hn _ (delta_nn _ _))
  simpa using sum_le_sum (s := univ) (fun n _ => hs n)

def common (F : Finset ℕ) (n m : Fin M) := delta F (drift n m)

lemma energy_test (hc : F.card = k*s) {B : ℝ} (hb : addEnergy F ≤ B * (F.card:ℝ)^2) :
    EnergyTest k s (common (M := M) F) B := by
  refine ⟨fun _ _ => delta_nn _ _,fun n m => ?_,?_,?_⟩
  · simpa only [common,hc,Nat.cast_mul] using delta_le F (drift n m)
  · simpa only [common,id,delta_sum,hc,Nat.cast_mul] using
      across (M := M) F id rfl (fun _ h => h)
  · have hh := (across (M := M) F (·^2) (by simp) (fun _ _ => sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
    simpa only [common,hc,Nat.cast_mul,mul_assoc] using hh

end Erdos749.Mixed
