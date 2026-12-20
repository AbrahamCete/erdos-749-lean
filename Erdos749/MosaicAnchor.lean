import Erdos749.MosaicInfluence

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Mosaic

/-! Select one large reflected piece in each exceptional union.
Either it already pays the small residual bill, or it is a main
four-to-four transfer and a fifth fresh vertex still has to be paid. -/

open Quint
variable {X Y S T A U B : V} {n i j m R : ℕ}

structure Frame (X Y A B : V) : Prop where
  old : A ⊆ X
  fresh : B ⊆ Y
  size : 8 ≤ A.card + B.card
  mirror : Mirror (A ∪ B)
  extra : Main A B → B ≠ Y

lemma anchor (hd : Disjoint X Y) (hz : 9 ≤ (X ∪ Y).card) (hc : cover (X ∪ Y)) :
    ∃ A B, Frame X Y A B := by
  by_contra hn
  have he (i) (hi : i ∈ X ∪ Y) :
      ∃ n, Core n Y ∧ i ≤ n ∧ n-i ∈ X ∪ Y := by
    obtain ⟨U,hU,hu,h₀,hm⟩ := hc i hi
    let A := U ∩ X
    let B := U ∩ Y
    have h₁ : A ⊆ X := inter_subset_right
    have h₂ : B ⊆ Y := inter_subset_right
    have hh : A ∪ B = U := by
      unfold A B
      rw [← inter_union_distrib_left,inter_eq_left.mpr hU]
    have hg : 8 ≤ A.card + B.card := h₀.trans (hh ▸ card_union_le A B)
    have h₃ : Main A B ∧ B = Y := by
      by_contra hw
      exact hn ⟨A,B,h₁,h₂,hg,hh.symm ▸ hm,fun g h => hw ⟨g,h⟩⟩
    obtain ⟨⟨n,hA,hB⟩,hBY⟩ := h₃
    have hs := hA.1.1.union hB.1.1
    rw [hh] at hs
    exact ⟨n,hBY ▸ hB,(hs i hu).1,hU (hs i hu).2⟩
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < (X ∪ Y).card)
  obtain ⟨n,hY,_⟩ := he i hi
  have hsym : Sym n (X ∪ Y) := by
    intro j hj
    obtain ⟨m,hY',hm⟩ := he j hj
    rwa [hY.1.1.unique hY'.1.1 (card_pos.mp (by rw [hY.2];decide))]
  rw [card_union_of_disjoint hd] at hz
  apply hn
  refine ⟨X,Y,subset_refl _,subset_refl _,by omega,⟨n,hsym⟩,?_⟩
  rintro ⟨_,h₁,h₂⟩
  rw [h₁.2,h₂.2] at hz
  contradiction

lemma Frame.rest (h : Frame X Y A B) (hd : Disjoint X Y) (hy : Y.card ≤ 5)
    (hn : ¬Main A B) : Rest A B :=
  ⟨(hd.mono_left h.old).mono_right h.fresh,(card_le_card h.fresh).trans hy,h.size,h.mirror,hn⟩

lemma Frame.remainder (h : Frame X Y A B) (hd : Disjoint X Y)
    (hx : X.card ≤ 5) (hy : Y.card ≤ 5) :
    (Y \ B).card ≤ 2 ∧ Disjoint (X ∪ B) (Y \ B) := by
  have := card_le_card h.old
  have := h.size
  rw [card_sdiff_of_subset h.fresh]
  exact ⟨by omega,disjoint_left.mpr fun _ hi hj =>
    (mem_union.mp hi).elim (fun g => disjoint_left.mp hd g (mem_sdiff.mp hj).1)
      (mem_sdiff.mp hj).2⟩

end Erdos749.Moment.Mosaic
