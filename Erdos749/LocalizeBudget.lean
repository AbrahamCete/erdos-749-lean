import Erdos749.LocalizeScalar

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Localize

/-! A set of at most three vertices contains at most one full strict
pair. There are also at most three possible left or right endpoints.
These counts keep the localizing bound independent of the horizon. -/

variable {a : Coin} {X Y S T U B : V} {n i : ℕ}

def duo (n i : ℕ) : V := {i,n-i}

structure Frame (n : ℕ) (S B : V) : Prop where
  sub : B ⊆ slots n
  leg : ∀ i ∈ B, duo n i ⊆ S

lemma Frame.neq (h : Frame n S B) (hi : i ∈ B) : i ≠ n-i :=
  ((slot _ _).mp (h.sub hi)).ne

lemma Frame.size (h : Frame n S B) (hi : i ∈ B) : (duo n i).card = 2 := by
  simp [duo,h.neq hi]

lemma Frame.wt (h : Frame n S B) (hi : i ∈ B) (a : Coin) :
    Octa.wt a (duo n i) = a.prob n i := by
  simp [Octa.wt,duo,h.neq hi,Coin.prob]

lemma Frame.left (h : Frame n S B) (hi : i ∈ B) : i ∈ S :=
  h.leg _ hi (by simp [duo])

lemma Frame.right (h : Frame n S B) (hi : i ∈ B) : n-i ∈ S :=
  h.leg _ hi (by simp [duo])

def short (S : V) (f : M) := (∀ X, 0 ≤ f X) ∧ (∀ X ⊆ S, 3 < X.card → f X = 0)

lemma unit_short (a : Coin) (S : V) (c : M) :
    short S (unitCost a (proj a S c ∅)) := by
  refine ⟨unit_pos _ _,?_⟩
  intro X _ hc
  simp [unitCost,proj_zero a S c ∅ hc]

lemma attach {f : M} (hs : short S f) (ht : T ⊆ S) (hu : U ⊆ T) :
    ∑ X ∈ three (S \ T), f (X ∪ U) ≤
      ∑ Y ∈ three S, if U ⊆ Y then f Y else 0 := by
  have hh (X) (hx : X ∈ three (S \ T)) :
      X ∪ U ⊆ S ∧ Disjoint X T := by
    have hu' := (in_three.mp hx).1
    exact ⟨union_subset (hu'.trans sdiff_subset) (hu.trans ht),
      Disjoint.mono_left hu' sdiff_disjoint⟩
  have he : (∑ Y ∈ three S, if U ⊆ Y then f Y else 0) =
      ∑ Y ∈ S.powerset, if U ⊆ Y then f Y else 0 := by
    refine sum_subset (filter_subset _ _) fun Y hy hn => ?_
    have hc : 3 < Y.card := lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨hy,h⟩))
    simp [hs.2 Y (mem_powerset.mp hy) hc]
  rw [he]
  refine sum_le_sum_of_injOn (fun X => X ∪ U) ?_ ?_ ?_ ?_
  · intro X hx Y hy hxy
    have hX := Disjoint.mono_right hu (hh X hx).2
    have hY := Disjoint.mono_right hu (hh Y hy).2
    change X ∪ U = Y ∪ U at hxy
    rw [← union_sdiff_cancel_right hX,hxy,union_sdiff_cancel_right hY]
  · exact image_subset_iff.mpr fun X hx => mem_powerset.mpr (hh _ hx).1
  · intro X _
    rw [ite_eq_left subset_union_right]
  · intro Y _ _
    split <;> first | exact hs.1 _ | exact le_rfl

lemma Frame.once (h : Frame n S B) (hc : X.card ≤ 3) :
    (B.filter fun i => duo n i ⊆ X).card ≤ 1 := by
  let R := B.filter fun i => duo n i ⊆ X
  have hs : R ⊆ slots n := (filter_subset _ _).trans h.sub
  have ht : ends n R ⊆ X := by
    intro x hx
    obtain hh|hh := mem_union.mp hx
    · exact (mem_filter.mp hh).2 (by simp [duo])
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
    exact (mem_filter.mp hi).2 (by simp [duo])
  have hr := card_le_card ht
  rw [ends_card hs] at hr
  change R.card ≤ 1
  omega

def pay (n : ℕ) (S B : V) (f : ℕ → V → ℝ) :=
  ∑ i ∈ B, ∑ U ∈ three (S \ duo n i), f i U

lemma Frame.pair_cost (h : Frame n S B) {f : M} (hf : short S f) :
    pay n S B (fun i U => f (U ∪ duo n i)) ≤
      ∑ X ∈ three S, if X.card ≤ 1 then 0 else f X := by
  rw [pay]
  refine (sum_le_sum fun i hi => attach hf (h.leg i hi) (subset_refl _)).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun X hx => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  split
  · next hc =>
      have he : (B.filter fun i => duo n i ⊆ X) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        have hh := card_le_card (mem_filter.mp hi).2
        rw [h.size (mem_filter.mp hi).1] at hh
        omega
      simp [he]
  · exact mul_le_of_le_one_left (hf.1 _) (by exact_mod_cast h.once (in_three.mp hx).2)

lemma Frame.one_cost (h : Frame n S B) {f : M} (hf : short S f) {g : ℕ → ℕ}
    (hi : Set.InjOn g (↑B : Set ℕ)) (hg : ∀ i ∈ B, g i ∈ duo n i) :
    pay n S B (fun i U => f (insert (g i) U)) ≤ 3 * ∑ X ∈ three S, f X := by
  unfold pay
  have hh (i) (hu : i ∈ B) : (∑ U ∈ three (S \ duo n i), f (insert (g i) U)) ≤
      ∑ X ∈ three S, if g i ∈ X then f X else 0 := by
    simpa [union_comm] using attach hf (h.leg i hu) (singleton_subset_iff.mpr (hg i hu))
  refine (sum_le_sum hh).trans ?_
  rw [sum_comm,Finset.mul_sum]
  refine sum_le_sum fun X hx => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf.1 X)
  have hc : (B.filter fun i => g i ∈ X).card ≤ X.card := by
    rw [← card_image_of_injOn (hi.mono (by exact_mod_cast filter_subset _ _))]
    exact card_le_card (image_subset_iff.mpr fun _ hj => (mem_filter.mp hj).2)
  exact_mod_cast hc.trans (in_three.mp hx).2

lemma Frame.single_cost (h : Frame n S B) (a : Coin) (c : M) :
    let b := proj a S c ∅
    pay n S B (fun i U => singleCost a b i (n-i) U) ≤ 6 * totalCost a S b := by
  have hh := h.one_cost (unit_short a S c) (g := fun i => i) (fun _ _ _ _ h => h)
    (fun i _ => by simp [duo])
  have ht := h.one_cost (unit_short a S c) (Exposure.images h.sub) (fun i _ => by simp [duo])
  simp only [pay,singleCost,totalCost,sum_add_distrib] at *
  linarith only [hh,ht]

end Erdos749.Moment.Localize
