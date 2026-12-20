import Erdos749.OrchardPerturb

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {A B I : Type} [Zero B] {E : Finset I} {X : Finset A} {R : Finset B}
  {K m : ℕ} {key : I → A} {mark : I → B} {f g : A → B}

/-- A bounded number of hits per key, with O(alphabet size) initial
candidates, has bounded moments of every fixed order. -/
theorem SmallKeys.moment (h : SmallKeys E key mark X R K) (hr : R.Nonempty) (m : ℕ) :
    ∑ f ∈ tables X R, ((hits E key mark f).card + 1) ^ m ≤
      (tables X R).card * (K + 1) ^ (m * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let Z (f : A → B) := ((hits E key mark f).card + 1) ^ m
    let W := tables X R
    let F (i : I) := ∑ f ∈ W with f (key i) = mark i, Z f
    let L := ∑ f ∈ W, Z f
    have hh : ∑ i ∈ E, F i ≤ K * ((K + 1) ^ m * L) := by
      apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr hr)
      rw [Finset.sum_mul]
      calc
        _ ≤ E.card * ((K + 1) ^ m * L) := by
          simpa using sum_le_card_nsmul E _ _ fun i hi => h.perturb hi m
        _ ≤ _ := (Nat.mul_le_mul_right _ h.short).trans (le_of_eq (by ac_rfl))
    have he : ∑ f ∈ W, Z f * (hits E key mark f).card = ∑ i ∈ E, F i := by
      simp only [F, sum_filter, hits, card_filter, Finset.mul_sum]
      rw [sum_comm]
      simp only [mul_ite, mul_one, mul_zero]
    simp_rw [pow_succ, mul_add, mul_one, sum_add_distrib]
    change (∑ f ∈ W, Z f * (hits E key mark f).card) + L ≤ _
    rw [he]
    calc
      _ ≤ K * ((K + 1) ^ m * L) + (K + 1) ^ m * L := Nat.add_le_add hh
        (Nat.le_mul_of_pos_left _ (pow_pos (Nat.succ_pos _) _))
      _ = (K + 1) ^ (m + 1) * L := by rw [pow_succ]; ring
      _ ≤ _ := (Nat.mul_le_mul_left ((K + 1) ^ (m + 1)) ih).trans (by
        rw [mul_left_comm, ← pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by nlinarith)))

/-- For distinct keys, each fixed sublist of size m prescribes m
independent uniform values. This bound allows inconsistent prescriptions. -/
theorem tail_bound (hkey : ∀ i ∈ E, key i ∈ X) (hi : Set.InjOn key E) (mark : I → B)
    (R : Finset B) (m : ℕ) :
    ((tables X R).filter (fun f => m ≤ (hits E key mark f).card)).card * R.card ^ m ≤
    E.card ^ m * (tables X R).card := by
  let H (U : Finset I) := (tables X R).filter fun f => U ⊆ hits E key mark f
  have hh (U) (hu : U ∈ powersetCard m E) :
      (H U).card * R.card ^ m ≤ (tables X R).card := by
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hu
    have ha : (U.image key).card = m := (card_image_iff.mpr (hi.mono hs)).trans hc
    rw [← ha]
    apply forget (filter_subset _ _) (image_subset_iff.mpr (fun _ hx => hkey _ (hs hx)))
    intro f hf g hg a ha'
    obtain ⟨i, hi', rfl⟩ := mem_image.mp ha'
    exact (in_hits.mp ((mem_filter.mp hf).2 hi')).2.trans
      (in_hits.mp ((mem_filter.mp hg).2 hi')).2.symm
  have hs : (tables X R).filter (fun f => m ≤ (hits E key mark f).card) ⊆
      (powersetCard m E).biUnion H := by
    intro f hf
    obtain ⟨hf, hh'⟩ := mem_filter.mp hf
    obtain ⟨U, hu, hc⟩ := exists_subset_card_eq hh'
    exact mem_biUnion.mpr ⟨U, mem_powersetCard.mpr ⟨hu.trans (filter_subset _ _), hc⟩,
      mem_filter.mpr ⟨hf, hu⟩⟩
  apply (Nat.mul_le_mul_right _ (card_le_card hs)).trans
  apply (union_bound hh).trans
  rw [card_powersetCard]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)

end Erdos749.Orchard
