import Erdos749.RelayCuts
import Erdos749.CascadeStock

open Finset Real AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Relay

namespace Plan
variable (a : Plan) {p k l L : ℕ} {R : Row p} {s : a.Region} {x y : a.core.Label}
    {τ : ℕ → Word → Word}

abbrev Maps := ℕ → Word → Word
abbrev Pairing := a.core.Label × a.core.Label

def packed (τ : Maps) (k : ℕ) (x : a.core.Label) : Word :=
  join a.core.A (a.core.raw k x) (τ k (a.key (a.recent k) k x))
def project (τ : Maps) (s : a.Region) (k : ℕ) (x : a.core.Label) : Word :=
  join a.core.A (a.key s k x) (τ k (a.key (a.recent k) k x))
def ink (τ : Maps) (k l : ℕ) (x : a.Pairing) : Link :=
  (a.packed τ k x.1,a.packed τ l x.2)
def part (τ : Maps) (k l : ℕ) (x : a.Pairing) : Link :=
  (a.project τ (a.region k l) k x.1,a.project τ (a.region k l) l x.2)

def book (R : Row p) (L : ℕ) (τ : Maps) : Book :=
  fun k => (a.kept R L k (τ k)).image (a.packed τ k)
def deck (R : Row p) (L : ℕ) (τ : Maps) (k l : ℕ) :=
  a.kept R L k (τ k) ×ˢ a.kept R L l (τ l)
def agreement (R : Row p) (L : ℕ) (τ : Maps) (k l : ℕ) (x : a.Pairing) :=
  (a.deck R L τ k l).filter (fun y => Same R k l (a.ink τ k l x) (a.ink τ k l y))

lemma packed_lead (τ k x) : a.lead (a.packed τ k x) = a.core.raw k x :=
  top_join (a.core.short _ _) _
lemma part_lead (τ s k x) : a.lead (a.project τ s k x) = a.key s k x :=
  top_join (a.core.short _ _) _
lemma part_tag (τ s k x) :
    a.tag (a.project τ s k x) = τ k (a.key (a.recent k) k x) :=
  rest_join a.core.positive (a.core.short _ _) _

lemma isolate (τ s k x) :
    a.packed τ k x = a.project τ s k x + a.key sᶜ k x := by
  funext i
  have hh := congrFun (a.core.raw_sum k s x) i
  simp only [packed,project,key,join,Pi.add_apply] at hh ⊢
  omega

lemma packed_in (hf : a.Fits R L k (τ k)) (hx : x ∈ a.kept R L k (τ k)) :
    a.packed τ k x ∈ a.full univ k :=
  mem_image.mpr ⟨(a.core.raw k x,τ k (a.key (a.recent k) k x)),mem_product.mpr
    ⟨mem_image_of_mem _ (mem_sdiff.mp hx).1,hf.1 _⟩,rfl⟩

lemma part_in (hf : a.Fits R L k (τ k)) (hx : x ∈ a.kept R L k (τ k)) :
    a.project τ s k x ∈ a.full s k :=
  mem_image.mpr ⟨(a.key s k x,τ k (a.key (a.recent k) k x)),mem_product.mpr
    ⟨mem_image_of_mem _ (a.core.cut_in (mem_sdiff.mp hx).1 s),hf.1 _⟩,rfl⟩

lemma part_pool {x : a.Pairing} (hf : a.Fits R L k (τ k)) (hg : a.Fits R L l (τ l))
    (hx : x ∈ a.deck R L τ k l) : a.part τ k l x ∈ a.layers k l := by
  obtain ⟨hu,hv⟩ := mem_product.mp hx
  exact mem_product.mpr ⟨a.part_in hf hu,a.part_in hg hv⟩

lemma works {x : a.Pairing} (h : a.Near k l) :
    a.tag (a.part τ k l x).1 = τ k (a.lead (a.part τ k l x).1) := by
  simp only [part,a.part_tag,a.part_lead,region,h,↓reduceIte]

lemma thin_book (hf : a.Fits R L k (τ k)) :
    Small k a.D (a.book R L τ k) := by
  intro u hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  exact a.fit _ _ _ (a.packed_in hf hx)

lemma book_size (τ : Maps) :
    (a.book R L τ k).card = (a.kept R L k (τ k)).card := by
  apply card_image_of_injOn
  intro x hx y hy he
  apply a.core.injective k univ (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1
  simpa only [a.packed_lead] using congrArg a.lead he

lemma in_deck {X : Link} (h : X ∈ Cascade.pairs (a.book R L τ) k l) :
    ∃ x ∈ a.deck R L τ k l, a.ink τ k l x = X := by
  rcases X with ⟨u,v⟩
  obtain ⟨hu,hv⟩ := mem_product.mp h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  exact ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

lemma card_ink (x : a.Pairing) :
    freq R (a.book R L τ) k l (a.ink τ k l x) ≤ (a.agreement R L τ k l x).card := by
  apply le_trans _ (card_image_le (s := a.agreement R L τ k l x) (f := a.ink τ k l))
  apply card_le_card
  intro Y hY
  obtain ⟨hY,he⟩ := mem_filter.mp hY
  obtain ⟨y,hy,rfl⟩ := a.in_deck hY
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,he⟩,rfl⟩

end Plan

end Erdos749.Relay
