import Erdos749.SextetMass

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Sextet

open Mosaic Quint Localize
variable {P X Y Z D A B U S T F J : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

/-- An entry can only see vertices covered by reflections of size at least eight. -/
structure Witness (P D X : V) (n : ℕ) : Prop where
  inside : X ⊆ P ∪ D
  sym : Sym n X
  big : 8 ≤ X.card

def Visible (P D : V) := ∀ i ∈ D, ∃ X n, i ∈ X ∧ Witness P D X n

lemma Witness.size (h : Witness P D X n) (hd : D.card ≤ 6) : 1 < (X ∩ P).card := by
  have hh : X \ P ⊆ D := fun _ hi =>
    (mem_union.mp (h.inside (mem_sdiff.mp hi).1)).resolve_left (mem_sdiff.mp hi).2
  have := card_le_card hh
  have := card_sdiff_add_card_inter X P
  have := h.big; omega

lemma Witness.swap (h : Witness P D X n) : Witness D P X n :=
  ⟨by rw [union_comm]; exact h.inside,h.sym,h.big⟩

lemma Witness.outside (h : Witness P D X n) (hn : n ∉ values P)
    (hi : i ∈ X ∩ P) : n-i ∈ D ∧ n-i ∉ P ∧ n-i ∈ X := by
  obtain ⟨hx,hp⟩ := mem_inter.mp hi
  obtain ⟨he,hm⟩ := h.sym _ hx
  have hh : n-i ∉ P := fun hu => hn (sum_known hp hu (by omega))
  exact ⟨(mem_union.mp (h.inside hm)).resolve_left hh,hh,hm⟩

lemma paired_new (hi : i ∈ P) (hj : j ∈ P) (he : i ≤ n) (he' : j ≤ n) :
    Mutual P (n-i) (n-j) :=
  ⟨mate (sum_known (mem_insert_self _ _) (mem_insert_of_mem hi) (by omega : n-i+i = n))
    (mem_insert_of_mem hj) (by omega),
   mate (sum_known (mem_insert_self _ _) (mem_insert_of_mem hj) (by omega : n-j+j = n))
    (mem_insert_of_mem hi) (by omega)⟩

lemma Witness.move (h : Witness P D X n) (hi : i ∈ X) (he : i ∈ D)
    (hd : D.card ≤ 6) : Move P D := by
  by_cases hn : n ∈ values P
  · obtain ⟨hl,hh⟩ := h.sym _ hi
    refine ⟨i,he,?_⟩
    rcases mem_union.mp (h.inside hh) with hp | hb
    · exact Or.inl (mate hn hp (by omega))
    by_cases hz : n-i=i
    · exact Or.inl (centre hn (by omega))
    · exact Or.inr ⟨_,hb,hz,matched hn (by omega)⟩
  obtain ⟨j,hj,k,hk,hne⟩ := one_lt_card.mp (h.size hd)
  have he := (h.sym _ (mem_inter.mp hj).1).1
  have he' := (h.sym _ (mem_inter.mp hk).1).1
  exact ⟨_,(h.outside hn hj).1,Or.inr ⟨_,(h.outside hn hk).1,
    by omega,paired_new (mem_inter.mp hj).2 (mem_inter.mp hk).2 he he'⟩⟩

lemma Visible.reach (h : Visible P D) (hd : D.card ≤ 6) : Reach P D := by
  intro Q B hp hb he hn
  obtain ⟨i,hi⟩ := hn
  obtain ⟨X,n,hx,hs⟩ := h _ (hb hi)
  have hh : P ∪ D ⊆ Q ∪ B := union_subset (hp.trans subset_union_left) he
  exact (show Witness Q B X n from ⟨hs.inside.trans hh,hs.sym,hs.big⟩).move hx hi
    ((card_le_card hb).trans hd)

lemma Witness.new_pair (h : Witness X Y S n) (hn : n ∈ values X)
    (hb : ¬ Burn X (Y \ X)) (hi : i ∈ S) (hx : i ∉ X) :
    n-i ∈ Y \ X ∧ n-i ≠ i := by
  obtain ⟨he,hm⟩ := h.sym _ hi
  have hh := bare hb (mem_sdiff.mpr ⟨(mem_union.mp (h.inside hi)).resolve_left hx,hx⟩)
  have ht : n-i ∉ X := fun hz => hh (mate hn hz (by omega))
  exact ⟨mem_sdiff.mpr ⟨(mem_union.mp (h.inside hm)).resolve_left ht,ht⟩,
    fun hz => hh (centre hn (by omega))⟩

lemma Witness.few (h : Witness X Y S n) (hn : n ∉ values X)
    (hb : ¬ Burn X (Y \ X)) (hy : Y.card ≤ 6) : (S ∩ X).card ≤ 2 := by
  obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp (h.size hy)
  have hh : S ∩ X ⊆ {i,j} := by
    intro k hk
    by_contra ht
    simp only [mem_insert,mem_singleton,not_or] at ht
    have hu (i) (hi : i ∈ S ∩ X) : n-i ∈ Y \ X :=
      mem_sdiff.mpr ⟨(h.outside hn hi).1,(h.outside hn hi).2.1⟩
    have he (i) (hi : i ∈ S ∩ X) : i ≤ n := (h.sym _ (mem_inter.mp hi).1).1
    have h1 := he i hi; have h2 := he j hj; have h3 := he k hk
    have hp := paired_new (mem_inter.mp hi).2 (mem_inter.mp hj).2 h1 h2
    have hv := unspent hb (hu i hi) (hu j hj) (by omega) hp (hu k hk) (by omega) (by omega)
    exact hv (mate (sum_known (mem_union_right X (mem_insert_self (n-i) _))
      (mem_union_left _ (mem_inter.mp hi).2) (by omega : n-i+i=n))
      (mem_union_left _ (mem_inter.mp hk).2) (by omega))
  exact (card_le_card hh).trans ((card_insert_le _ _).trans (by simp))

end Erdos749.Moment.Sextet
