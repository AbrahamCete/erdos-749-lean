import Erdos749.OrchardTables

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {A B I : Type} [Zero B] {X S : Finset A} {R : Finset B} {f : A → B}
variable {k K Z : ℕ}

theorem monochrome (hs : S ⊆ X) (hk : S.card = k + 1) (hr : R.Nonempty) :
    ((tables X R).filter (fun f => Fixed S f)).card * R.card ^ k ≤
      (tables X R).card := by
  let E := (tables X R).filter (fun f => Fixed S f)
  let H (b : B) := E.filter (fun f => ∀ i ∈ S, f i = b)
  have he : E ⊆ R.biUnion H := by
    intro f hf
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < S.card by omega)
    have hh := mem_filter.mp hf
    exact mem_biUnion.mpr ⟨f i, (tables_mem.mp hh.1).1 _ (hs hi),
      mem_filter.mpr ⟨hf, fun j hj => hh.2 j hj i hi⟩⟩
  have hh (b : B) (_ : b ∈ R) : (H b).card * R.card ^ S.card ≤ (tables X R).card := by
    apply forget ((filter_subset _ _).trans (filter_subset _ _)) hs
    intro f hf g hg i hi
    exact ((mem_filter.mp hf).2 i hi).trans ((mem_filter.mp hg).2 i hi).symm
  have h := (Nat.mul_le_mul_right _ (card_le_card he)).trans (union_bound hh)
  rw [hk, pow_succ, ← mul_assoc, mul_comm R.card] at h
  exact Nat.le_of_mul_le_mul_right h (card_pos.mpr hr)

theorem sparse_conflicts {U : Finset (Finset A)} (hs : ∀ S ∈ U, S ⊆ X ∧ S.card = k + 1)
    (hR : R.Nonempty) (h : 2 * U.card ≤ X.card * R.card ^ k) :
    ∃ f ∈ tables X R, 2 * (U.filter (fun S => Fixed S f)).card ≤ X.card := by
  let W := tables X R
  let c (f : A → B) := (U.filter (fun S => Fixed S f)).card
  have he : ∑ f ∈ W, c f = ∑ S ∈ U, (W.filter (fun f => Fixed S f)).card := by
    simp only [c, Finset.card_filter]
    rw [sum_comm]
  have hc : (∑ f ∈ W, c f) * R.card ^ k ≤ U.card * W.card := by
    rw [he, sum_mul]
    simpa using sum_le_card_nsmul U _ W.card fun S hS =>
      monochrome (hs S hS).1 (hs S hS).2 hR
  by_contra! hh
  have h' : (∑ _ ∈ W, X.card) < ∑ f ∈ W, 2 * c f :=
    sum_lt_sum_of_nonempty (card_pos.mp (tables_pos X hR)) hh
  rw [← mul_sum, sum_const, smul_eq_mul] at h'
  have ht := Nat.mul_lt_mul_of_pos_right h' (pow_pos (card_pos.mpr hR) k)
  apply (not_le_of_gt ht)
  calc
    _ = 2 * ((∑ f ∈ W, c f) * R.card ^ k) := by ac_rfl
    _ ≤ 2 * (U.card * W.card) := Nat.mul_le_mul_left _ hc
    _ = 2 * U.card * W.card := by ac_rfl
    _ ≤ _ := (Nat.mul_le_mul_right W.card h).trans (le_of_eq (by ac_rfl))

omit [Zero B] in
lemma largest (f : A → B) (hR : R.Nonempty) (h : ∀ a ∈ X, f a ∈ R) :
    ∃ b ∈ R, X.card ≤ R.card * (X.filter fun a => f a = b).card := by
  obtain ⟨b, hb, hh⟩ := R.exists_max_image (fun b => (X.filter fun a => f a = b).card) hR
  refine ⟨b, hb, ?_⟩
  rw [card_eq_sum_card_fiberwise (show Set.MapsTo f X R from fun _ => h _)]
  simpa using sum_le_card_nsmul R _ _ hh

/-- Thin a palette by deleting one point of each monochromatic forbidden
tuple, then taking a largest remaining colour class. -/
theorem colour {F : Finset (Finset A)} (hF : ∀ S ∈ F, S ⊆ X ∧ S.card ≤ K)
    (hR : R.Nonempty) (h : 2 * (F.card * K ^ (k + 1)) ≤ X.card * R.card ^ k) :
    ∃ Y ⊆ X, X.card ≤ 2 * R.card * Y.card ∧ ∀ S ∈ F, (S ∩ Y).card ≤ k := by
  let U := F.biUnion (powersetCard (k + 1))
  have hs : ∀ S ∈ U, S ⊆ X ∧ S.card = k + 1 := by
    intro S hS
    obtain ⟨T, hT, hs⟩ := mem_biUnion.mp hS
    exact ⟨(mem_powersetCard.mp hs).1.trans (hF _ hT).1, (mem_powersetCard.mp hs).2⟩
  have hc : U.card ≤ F.card * K ^ (k + 1) := by
    apply card_biUnion_le_card_mul
    intro S hS
    rw [card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (hF S hS).2 _)
  obtain ⟨f, hf, he⟩ := sparse_conflicts hs hR ((Nat.mul_le_mul_left 2 hc).trans h)
  let W := U.filter fun S => Fixed S f
  have hx (S : Finset A) (hS : S ∈ W) : ∃ a : A, a ∈ S :=
    card_pos.mp (by rw [(hs S (mem_filter.mp hS).1).2]; omega)
  let D := W.attach.image fun S => (hx S.val S.property).choose
  have hd : D.card ≤ W.card := card_image_le.trans (le_of_eq card_attach)
  have hd' : D ⊆ X := by
    intro a ha
    obtain ⟨S, -, rfl⟩ := mem_image.mp ha
    exact (hs S.val (mem_filter.mp S.property).1).1 (hx S.val S.property).choose_spec
  obtain ⟨b, -, hb⟩ := largest (X := X \ D) f hR fun a ha =>
    (tables_mem.mp hf).1 a (mem_sdiff.mp ha).1
  refine ⟨(X \ D).filter (fun a => f a = b), (filter_subset _ _).trans sdiff_subset, ?_, ?_⟩
  · rw [card_sdiff_of_subset hd'] at hb
    change 2 * W.card ≤ X.card at he
    rw [mul_assoc]
    exact (show X.card ≤ 2 * (X.card - D.card) by omega).trans (Nat.mul_le_mul_left 2 hb)
  intro S hS
  by_contra! hh
  obtain ⟨T, ht, ht'⟩ := exists_subset_card_eq hh
  have htU : T ∈ U := mem_biUnion.mpr ⟨S, hS,
    mem_powersetCard.mpr ⟨ht.trans inter_subset_left, ht'⟩⟩
  have htW : T ∈ W := mem_filter.mpr ⟨htU, fun x ex y ey =>
    (mem_filter.mp (mem_inter.mp (ht ex)).2).2.trans
      (mem_filter.mp (mem_inter.mp (ht ey)).2).2.symm⟩
  have ha := (hx T htW).choose_spec
  exact (mem_sdiff.mp (mem_filter.mp (mem_inter.mp (ht ha)).2).1).2
    (mem_image.mpr ⟨⟨T, htW⟩, mem_attach _ _, rfl⟩)

end Erdos749.Orchard
