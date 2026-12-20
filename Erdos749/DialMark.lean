import Erdos749.DialDecay

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Dial
open Trellis

open scoped BigOperators
open Function
variable {a b c d e f g i j k l m n p q r s t u v w M T R : ℕ}
variable {x y z : ZMod p}
variable [Fact p.Prime]
variable {α β : Pair} {c₁ c₂ : Fin T}

abbrev Dye (p T : ℕ) := ZMod p → Fin T

def Labeled (M R : ℕ) (f : Dye p T) (c : Fin T) (x : ZMod p) :=
  x ∈ grid p R ∧ ∀ z ∈ around R x, Core M R c z ∨ Free M R T z ∧ f z = c

variable {f : Dye p T}

namespace Layout
variable (h : Layout p M R T)
include h

lemma distinguish (hx : Labeled M R f c₁ x) (hy : Labeled M R f c₂ y)
    (he : Short (24*R) (2*(x-y))) : c₁ = c₂ := by
  rcases hx.2 y (mem_around.mpr ⟨hy.1,he⟩) with ha|⟨ha,hf⟩ <;>
    rcases hy.2 y (own hy.1) with hb|⟨hb,hg⟩
  · exact h.core_unique ha hb
  · exact (hb _ ha).elim
  · exact (ha _ hb).elim
  exact hf.symm.trans hg

def needed (h : Layout p M R T) (c : Fin T) (x y : ZMod p) (α : Pair) :=
  (around R (h.spoke c x α) ∪ around R (h.spoke c y α.swap)).filter (Free M R T)

lemma needed_size (c : Fin T) (x y : ZMod p) (α : Pair) :
    (h.needed c x y α).card ≤ 128 :=
  (card_filter_le ..).trans ((card_union_le ..).trans
    (Nat.add_le_add (around_size h _) (around_size h _)))

lemma open_mem (ha : α ∈ h.openSet c₁ x y) :
    α ∈ ratios M ∧ α ∉ h.blocked c₁ x ∧ α.swap ∉ h.blocked c₁ y := by
  obtain ⟨ha,he⟩ := Finset.mem_sdiff.mp ha
  exact ⟨ha,fun hg => he (mem_union_left _ hg),fun hg =>
    he (mem_union_right _ (mem_image.mpr ⟨_,hg,Prod.swap_swap _⟩))⟩

lemma needed_bound (c : Fin T) (x y z : ZMod p) :
    ((h.openSet c x y).filter fun a => z ∈ h.needed c x y a).card ≤ 2 := by
  by_cases hf : Free M R T z
  · let Q (a : Pair) := z ∈ around R (h.spoke c x a)
    let W (a : Pair) := z ∈ around R (h.spoke c y a.swap)
    have hq : ((h.openSet c x y).filter Q).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨ha,ha'⟩ := mem_filter.mp ha
      obtain ⟨hb,hb'⟩ := mem_filter.mp hb
      exact h.separate (h.open_mem ha).1 (h.open_mem hb).1 ha' hb' hf
    have hw : ((h.openSet c x y).filter W).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨ha,ha'⟩ := mem_filter.mp ha
      obtain ⟨hb,hb'⟩ := mem_filter.mp hb
      have hh := h.separate (swap_mem (h.open_mem ha).1) (swap_mem (h.open_mem hb).1)
        ha' hb' hf
      simpa using congrArg Prod.swap hh
    apply le_trans _ ((card_union_le ..).trans (Nat.add_le_add hq hw))
    apply card_le_card
    intro a ha
    obtain ⟨ha,hz⟩ := mem_filter.mp ha
    rcases mem_union.mp (mem_filter.mp hz).1 with he|he
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,he⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ha,he⟩)
  · apply le_trans (b:=0) _ (by decide)
    exact nonpos_iff_eq_zero.mpr (card_eq_zero.mpr
      (eq_empty_iff_forall_notMem.mpr fun _ h => hf (mem_filter.mp (mem_filter.mp h).2).2))

lemma no_intrusion (ha : α ∈ ratios M) (hg : α ∉ h.blocked c₁ x)
    (hy : y ∈ around R (h.spoke c₁ x α)) :
    Core M R c₁ y ∨ Free M R T y := by
  by_cases he : Core M R c₁ y
  · exact Or.inl he
  refine Or.inr fun e hc => hg (mem_biUnion.mpr
    ⟨e,mem_univ _,mem_filter.mpr ⟨ha,?_,y,hy,hc⟩⟩)
  exact fun hu => he (hu.symm ▸ hc)

lemma lit (ha : α ∈ h.openSet c₁ x y)
    (hw : Win (h.needed c₁ x y) c₁ α f) :
    Labeled M R f c₁ (h.spoke c₁ x α) ∧ Labeled M R f c₁ (h.spoke c₁ y α.swap) := by
  obtain ⟨ha,hx,hy⟩ := h.open_mem ha
  refine ⟨⟨h.spoke_mem ..,?_⟩,⟨h.spoke_mem ..,?_⟩⟩
  · intro z hz
    rcases h.no_intrusion ha hx hz with hh|hh
    · exact Or.inl hh
    exact Or.inr ⟨hh,hw _ (mem_filter.mpr ⟨mem_union_left _ hz,hh⟩)⟩
  intro z hz
  rcases h.no_intrusion (swap_mem ha) hy hz with hh|hh
  · exact Or.inl hh
  exact Or.inr ⟨hh,hw _ (mem_filter.mpr ⟨mem_union_right _ hz,hh⟩)⟩

end Layout

end Erdos749.Dial
