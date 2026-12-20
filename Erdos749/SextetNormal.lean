import Erdos749.SextetWitness

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Sextet

open Mosaic Quint Localize
variable {P X Y Z D A B U S T F J : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

structure Normal (X Y : V) : Prop where
  left : X.card ≤ 6
  right : Y.card ≤ 6
  old : ¬ Burn Y (X \ Y)
  new : ¬ Burn X (Y \ X)

lemma Normal.swap (h : Normal X Y) : Normal Y X :=
  ⟨h.right,h.left,h.new,h.old⟩

lemma Normal.known (h : Normal X Y) (hs : Witness X Y S n) : n ∈ values X := by
  by_contra hn
  have hh := hs.few hn h.new h.right
  have hu : S \ X ⊆ Y := fun _ hi =>
    (mem_union.mp (hs.inside (mem_sdiff.mp hi).1)).resolve_left (mem_sdiff.mp hi).2
  have he : S \ X = Y := eq_of_subset_of_card_le hu (by
    have := card_sdiff_add_card_inter S X
    have := hs.big; have := h.right; omega)
  have hy : 6 ≤ (S ∩ Y).card := by
    have hv : S ∩ Y = Y := inter_eq_right.mpr (he ▸ sdiff_subset)
    rw [hv,← he]
    have := card_sdiff_add_card_inter S X
    have := hs.big; omega
  have ht : n ∈ values Y := by
    by_contra hm
    have := hs.swap.few hm h.old h.left
    omega
  obtain ⟨i,hi,-⟩ := one_lt_card.mp (hs.size h.right)
  have hx : i ∉ Y := by rw [← he]; exact fun hu => (mem_sdiff.mp hu).2 (mem_inter.mp hi).2
  exact (mem_sdiff.mp (hs.swap.new_pair ht h.old (mem_inter.mp hi).1 hx).1).2
    (hs.outside hn hi).1

lemma Normal.similar (h : Normal X Y) (hs : Witness X Y S n) (ht : Witness X Y T m)
    (hi : i ∈ S ∩ T) (hx : i ∉ X) : n = m := by
  by_contra hne
  obtain ⟨hs',ht'⟩ := mem_inter.mp hi
  have hi' : i ∈ Y \ X := mem_sdiff.mpr ⟨(mem_union.mp (hs.inside hs')).resolve_left hx,hx⟩
  have he := (hs.sym _ hs').1
  have he' := (ht.sym _ ht').1
  have hn := h.known hs; have hm := h.known ht
  obtain ⟨hj,hj'⟩ := hs.new_pair hn h.new hs' hx
  obtain ⟨hk,hk'⟩ := ht.new_pair hm h.new ht' hx
  have hu := unspent h.new hi' hj hj' (matched hn (by omega)) hk hk' (by omega)
  exact hu (mate (values_mono subset_union_left hm)
    (mem_union_right _ (mem_insert_self _ _)) (by omega))

theorem Normal.unique (h : Normal X Y) (hs : Witness X Y S n)
    (ht : Witness X Y T m) : n = m := by
  by_contra hh
  have hu : S ∩ T ⊆ X ∩ Y := fun _ hi => mem_inter.mpr
    ⟨by_contra fun hx => hh (h.similar hs ht hi hx),
      by_contra fun hy => hh (h.swap.similar hs.swap ht.swap hi hy)⟩
  have := card_le_card hu
  have := card_le_card (union_subset hs.inside ht.inside)
  have := card_union_add_card_inter S T
  have := card_union_add_card_inter X Y
  have := hs.big; have := ht.big; have := h.left; have := h.right; omega

def Linked (X Y : V) :=
  ∀ i ∈ Y \ X, ∃ S n, i ∈ S ∧ Witness X Y S n

lemma Linked.seen (h : Linked X Y) : Visible X (Y \ X) := by
  intro i hi
  obtain ⟨S,n,hs,hh⟩ := h _ hi
  exact ⟨S,n,hs,⟨by rw [union_sdiff_self_eq_union]; exact hh.inside,hh.sym,hh.big⟩⟩

lemma Normal.pairs (h : Normal X Y) (hs : Witness X Y S n) (hl : Linked X Y) :
    Quint.Even n (Y \ X) := by
  have he (i) (hi : i ∈ Y \ X) : i ≤ n ∧ n-i ∈ Y \ X ∧ n-i ≠ i := by
    obtain ⟨T,m,ht,hh⟩ := hl _ hi
    have hne := h.unique hs hh
    subst m
    exact ⟨(hh.sym _ ht).1, hh.new_pair (h.known hh) h.new ht (mem_sdiff.mp hi).2⟩
  exact ⟨fun i hi => ⟨(he i hi).1,(he i hi).2.1⟩,fun i hi => by
    have := he i hi; omega⟩

end Erdos749.Moment.Sextet
