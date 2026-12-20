import Erdos749.ShieldCone

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Quint

/-! A centred extension of the degree-eight functional. We first price
all completions of a fixed three-, four- or five-set to a reflected set
of eight, nine or ten vertices. Only two-pair to two-pair transfers have
macroscopic weight. -/

variable {X Y S T : V} {i j n m : ℕ}

def Sym (n : ℕ) (X : V) : Prop := ∀ i ∈ X, i ≤ n ∧ n-i ∈ X

def Even (n : ℕ) (X : V) : Prop := Sym n X ∧ ∀ i ∈ X, 2*i ≠ n

def Core (n : ℕ) (X : V) : Prop := Even n X ∧ X.card = 4

def Mirror (X : V) : Prop := ∃ n, Sym n X

lemma Sym.unique (h : Sym n X) (g : Sym m X) (hx : X.Nonempty) : n = m := by
  let i := X.min' hx
  let j := X.max' hx
  have ha : i ∈ X := min'_mem X hx
  have hb : j ∈ X := max'_mem X hx
  have exact' (q) (f : Sym q X) : q = i+j := by
    have h₁ : i ≤ q-j := min'_le X _ (f j hb).2
    have h₂ : q-i ≤ j := le_max' X _ (f i ha).2
    have := (f j hb).1
    omega
  rw [exact' n h, exact' m g]

lemma Sym.sdiff (h : Sym n X) (g : Sym n Y) : Sym n (X \ Y) := by
  intro i hi
  obtain ⟨p,q⟩ := mem_sdiff.mp hi
  obtain ⟨b,t⟩ := h _ p
  refine ⟨b,mem_sdiff.mpr ⟨t,fun z => q ?_⟩⟩
  simpa [Nat.sub_sub_self b] using (g _ z).2

lemma Sym.union (h : Sym n X) (g : Sym n Y) : Sym n (X ∪ Y) := by
  intro i hi
  rcases mem_union.mp hi with a|a
  · exact ⟨(h i a).1,mem_union_left _ (h i a).2⟩
  · exact ⟨(g i a).1,mem_union_right _ (g i a).2⟩

lemma even_ends (hs : S ⊆ slots n) : Even n (ends n S) := by
  refine ⟨fun i hi => ⟨(mate hs hi).1,(mate hs hi).2.2⟩, ?_⟩
  intro i hi h
  have b := (slot n _).mp (hs (mate hs hi).2.1)
  unfold Octa.low at b
  omega

lemma Even.describe (h : Even n X) : orbits n X ⊆ slots n ∧ X = ends n (orbits n X) := by
  refine ⟨?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have := (h.1 _ hi).1
    have := h.2 _ hi
    rw [slot]
    unfold Octa.low
    omega
  · have hh (i : ℕ) (hi : i ∈ X) :
        Octa.low n i ∈ X ∧ n-Octa.low n i ∈ X := by
      obtain ⟨a,b⟩ := h.1 i hi
      rcases le_total i (n-i) with h|h
      · rw [Octa.low,min_eq_left h]; exact ⟨hi,b⟩
      · rw [Octa.low,min_eq_right h,Nat.sub_sub_self a]; exact ⟨b,hi⟩
    ext i
    constructor
    · intro hi
      have g : Octa.low n i ∈ orbits n X := mem_image_of_mem _ hi
      rcases le_total i (n-i) with h'|h'
      · rw [Octa.low,min_eq_left h'] at g; exact mem_union_left _ g
      · rw [Octa.low,min_eq_right h'] at g
        exact mem_union_right _ (mem_image.mpr ⟨_,g,Nat.sub_sub_self (h.1 _ hi).1⟩)
    · intro hi
      rcases mem_union.mp hi with b|b
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp b; exact (hh _ hu).1
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp b
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hj; exact (hh _ hu).2

lemma Even.size (h : Even n X) : X.card = 2*(orbits n X).card :=
  (congrArg card h.describe.2).trans (ends_card h.describe.1)

lemma Sym.even_of_card (h : Sym n X) (hx : X.card % 2 = 0) : Even n X := by
  refine ⟨h,fun i hi he => ?_⟩
  have f : Even n (X.erase i) := by
    rw [← sdiff_singleton_eq_erase]
    refine ⟨h.sdiff ?_,fun j hj => ?_⟩
    · intro j hj
      rw [mem_singleton] at hj
      rw [mem_singleton]
      omega
    · have hne := (mem_sdiff.mp hj).2
      rw [mem_singleton] at hne
      omega
  have := f.size
  rw [card_erase_of_mem hi] at this
  have := card_pos.mpr (show X.Nonempty from ⟨i,hi⟩)
  omega

lemma balanced_iff : Balanced X ↔ X.card = 8 ∧ Mirror X := by
  constructor
  · rintro ⟨n,S,h,g,rfl⟩
    exact ⟨by rw [ends_card h,g],n,(even_ends h).1⟩
  · rintro ⟨h,n,g⟩
    have f := g.even_of_card (by omega)
    exact ⟨n,_,f.describe.1,by have := f.size; omega,f.describe.2⟩

lemma Core.nonempty (h : Core n X) : X.Nonempty := card_pos.mp (by rw [h.2]; decide)

lemma Core.centre (h : Core n X) : n = (∑ i ∈ X, i) / 2 := by
  have e := ends_sum h.1.describe.1
  rw [← h.1.describe.2] at e
  have := h.1.size
  have := h.2
  rw [e]
  rw [show (orbits n X).card = 2 by omega]
  omega

end Erdos749.Moment.Quint
