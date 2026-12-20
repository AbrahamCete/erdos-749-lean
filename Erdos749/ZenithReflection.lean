import Erdos749.ZenithDeck

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Zenith

open Mosaic Quint Localize Sextet
variable {P X Y Z D A B U S T F J : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


/-- The mates of three distinct published points cost a third moment.
Put the largest-probability endpoint first. -/
lemma reveal (a : Coin) (h : Witness P D X n) (hv : n ∉ values P)
    (hd : D ⊆ range N) (hs : 2 < (X ∩ P).card) :
    ∃ Z ∈ triples a P N, Z ⊆ D := by
  let T := X ∩ P
  obtain ⟨i,hi,hu⟩ := T.exists_max_image (fun x => a.p (n-x)) (card_pos.mp (show 0 < (X ∩ P).card by omega))
  obtain ⟨j,hj,k,hk,hjk⟩ := one_lt_card.mp (show 1 < (T.erase i).card by
    rw [card_erase_of_mem hi];unfold T;omega)
  obtain ⟨hji,hj⟩ := mem_erase.mp hj
  obtain ⟨hki,hk⟩ := mem_erase.mp hk
  have he (x) (hx : x ∈ T) := (h.sym _ (mem_inter.mp hx).1).1
  have hi' := he _ hi; have hj' := he _ hj; have hk' := he _ hk
  have hb (x) (hx : x ∈ T) : n-x ∈ book (insert (n-i) P) :=
    (paired_new (mem_inter.mp hi).2 (mem_inter.mp hx).2 hi' (he x hx)).1
  have hm (x) (hx : x ∈ T) : n-x ∈ D := (h.outside hv hx).1
  exact ⟨_,holds_triple (mem_range.mp (hd (hm _ hi))) (hb _ hj) (hb _ hk)
    (by omega) (by omega) (by omega) (hu _ hj) (hu _ hk),
    insert_subset (hm _ hi) (insert_subset (hm _ hj) (singleton_subset_iff.mpr (hm _ hk)))⟩

/-- If only two old vertices participate at an unknown sum, the other
six points exhaust the opposite side. Both old vertices are forced there. -/
lemma reverse_double (hs : Witness X Y S n) (hn : n ∉ values X)
    (hh : (S ∩ X).card ≤ 2) (hy : Y.card ≤ 6) : Twice Y (X \ Y) := by
  have hd : S \ X ⊆ Y := fun _ hi =>
    (mem_union.mp (hs.inside (mem_sdiff.mp hi).1)).resolve_left (mem_sdiff.mp hi).2
  have he : S \ X = Y := eq_of_subset_of_card_le hd (by
    have := card_sdiff_add_card_inter S X
    have := hs.big; omega)
  have hc : 6 ≤ (S ∩ Y).card := by
    rw [inter_eq_right.mpr (show Y ⊆ S by rw [← he];exact sdiff_subset),← he]
    have := card_sdiff_add_card_inter S X
    have := hs.big; omega
  have ht : n ∈ values Y := by
    by_contra hm
    have hq : (S ∩ Y).card ≤ (S ∩ X).card := by
      refine card_le_card_of_injOn (fun i => n-i)
        (fun i hi => mem_inter.mpr ⟨(hs.swap.outside hm hi).2.2,(hs.swap.outside hm hi).1⟩) ?_
      intro i hi j hj h
      have := (hs.sym _ (mem_inter.mp hi).1).1
      have := (hs.sym _ (mem_inter.mp hj).1).1
      change n-i=n-j at h
      omega
    omega
  have hm (i) (hi : i ∈ S ∩ X) : i ∈ X \ Y ∧ i ∈ book Y := by
    have hx := (mem_inter.mp hi).2
    have hu := (hs.sym _ (mem_inter.mp hi).1).1
    exact ⟨mem_sdiff.mpr ⟨hx,by rw [← he];exact fun hu => (mem_sdiff.mp hu).2 hx⟩,
      mate ht (hs.outside hn hi).1 (by omega)⟩
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (hs.size hy)
  exact ⟨i,(hm _ hi).1,j,(hm _ hj).1,hij.symm,(hm _ hi).2,(hm _ hj).2⟩

def Mild (P D : V) := ∀ X n, Witness P D X n → n ∈ values P ∨ 2 < (X ∩ P).card

lemma mild_of_short (hd : D.card ≤ 5) : Mild P D := by
  intro X n hx
  right
  have hh : X \ P ⊆ D := fun _ hi =>
    (mem_union.mp (hx.inside (mem_sdiff.mp hi).1)).resolve_left (mem_sdiff.mp hi).2
  have := card_le_card hh
  have := card_sdiff_add_card_inter X P
  have := hx.big;omega

lemma mild_of_reverse (hy : Y.card ≤ 6) (ht : ¬ Twice Y (X \ Y)) : Mild X (Y \ X) := by
  intro S n hs
  by_contra! hh
  exact ht (reverse_double (show Witness X Y S n from
    ⟨by simpa only [union_sdiff_self_eq_union] using hs.inside,hs.sym,hs.big⟩) hh.1 hh.2 hy)

lemma visible_sweep (a : Coin) (hv : Visible P D) (hm : Mild P D) (hd : D ⊆ range N) :
    Sweep a P D N := by
  intro Q B hp hb hc i hi
  obtain ⟨X,n,hx,hs⟩ := hv _ (hb hi)
  have hu : Witness Q B X n :=
    ⟨hs.inside.trans (union_subset (hp.trans subset_union_left) hc),hs.sym,hs.big⟩
  by_cases hn : n ∈ values Q
  · obtain ⟨hl,hh⟩ := hs.sym _ hx
    rcases mem_union.mp (hu.inside hh) with hq | hq
    · exact Or.inl (mate hn hq (by omega))
    by_cases hz : n-i=i
    · exact Or.inl (centre hn (by omega))
    exact Or.inr (Or.inl ⟨_,hq,hz,by rwa [Nat.add_sub_of_le hl]⟩)
  have he := (hm _ _ hs).resolve_left (fun h => hn (values_mono hp h))
  exact Or.inr (Or.inr (reveal a hu hn (hb.trans hd) (he.trans_le
    (card_le_card (inter_subset_inter (subset_refl _) hp)))))

lemma visible_next (h : Visible P D) (A : V) : Visible (P ∪ A) (D \ A) := by
  intro i hi
  obtain ⟨X,n,hx,hs⟩ := h _ (mem_sdiff.mp hi).1
  refine ⟨X,n,hx,hs.inside.trans (union_subset (subset_union_left.trans subset_union_left) ?_),
    hs.sym,hs.big⟩
  intro j hj
  by_cases hh : j ∈ A
  · exact mem_union_left _ (mem_union_right _ hh)
  exact mem_union_right _ (mem_sdiff.mpr ⟨hj,hh⟩)

end Erdos749.Moment.Zenith
