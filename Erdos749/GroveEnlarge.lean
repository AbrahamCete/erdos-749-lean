import Erdos749.GroveTransfer

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Grove
open Larch Fjord Trellis Harbor Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D H J K L M N R T W : ℕ}

/-! Magnification of the anchored test, preserving every prefix at the
scale of complete blocks. The last half of the source horizon is a guard. -/

variable {A I : Set ℕ} {S : Calendar} {F : Finset ℕ}

def strip (a u : ℕ) := Ico (3*4^a) ((u+3)*4^a)

def missing (A : Set ℕ) (a u : ℕ) := (strip a u).filter (· ∉ A+A)

def Run (A : Set ℕ) (a u : ℕ) := ∀ t ∈ strip a u, t ∈ A+A

def Stamp (A : Set ℕ) (k a u : ℕ) :=
  ∀ v ≤ u, k*(missing A a v).card ≤ v*4^a

lemma digit (ht : t ∈ strip a u) :
    t/4^a-3 < u ∧ t%4^a + 4^a*(t/4^a-3+3) = t := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp ht
  have hp : 0 < 4^a := by positivity
  have hd := (Nat.le_div_iff_mul_le hp).mpr hl
  have hd' := (Nat.div_lt_iff_lt_mul hp).mpr hu
  rw [Nat.sub_add_cancel hd,Nat.mod_add_div]
  exact ⟨by omega,rfl⟩

lemma Copies.digit (h : Copies A S I) (ha : a ∈ I)
    (ht : t ∈ strip a u) (hx : t/4^a-3 ∈ support (S a)) : t ∈ A+A := by
  obtain ⟨x,hx,y,hy,he⟩ := mem_support.mp hx
  have := h a ha x hx y hy (t%4^a) (Nat.mod_lt _ (by positivity))
  rwa [he,(Grove.digit ht).2] at this

lemma Copies.missing (h : Copies A S I) (ha : a ∈ I) (u : ℕ) :
    (Grove.missing A a u).card ≤ (holes (S a) u).card * 4^a := by
  let f (z : ℕ × ℕ) := z.2+4^a*(z.1+3)
  have he : Grove.missing A a u ⊆ ((holes (S a) u) ×ˢ range (4^a)).image f := by
    intro t ht
    obtain ⟨ht,hh⟩ := mem_filter.mp ht
    have hu := Grove.digit ht
    exact mem_image.mpr ⟨(t/4^a-3,t%4^a),mem_product.mpr ⟨mem_sdiff.mpr
      ⟨mem_range.mpr hu.1,fun hz => hh (h.digit ha ht hz)⟩,
      mem_range.mpr (Nat.mod_lt _ (by positivity))⟩,hu.2⟩
  exact (card_le_card he).trans (card_image_le.trans (by rw [card_product,card_range]))

lemma Copies.stamp (h : Copies A S I) (ha : a ∈ I)
    (hh : ∀ v ≤ u, k*(holes (S a) v).card ≤ v) : Stamp A k a u := by
  intro v hv
  apply (Nat.mul_le_mul_left k (h.missing ha v)).trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (hh v hv)

lemma Copies.run (h : Copies A S I) (ha : a ∈ I)
    (hh : ∀ v < u, v ∈ support (S a)) : Run A a u :=
  fun _ ht => h.digit ha ht (hh _ (Grove.digit ht).1)

lemma strip_card (a u : ℕ) : (strip a u).card = u*4^a := by
  rw [strip,Nat.card_Ico,add_mul,Nat.add_sub_cancel]

lemma Run.count (h : Run A a u) : u*4^a ≤ (box (A+A) ((u+3)*4^a)).card := by
  rw [← strip_card a u]
  exact card_le_card (fun t ht => mem_box.mpr ⟨(mem_Ico.mp ht).2,h t ht⟩)

lemma crop (h : FiniteTest.test k K (2*u)) :
    ∃ F ⊆ range u, (∀ t, ways F F t ≤ K) ∧ (∀ v ≤ u, k*(holes F v).card ≤ v) := by
  obtain ⟨S,_,hs⟩ := h
  let F := S ∩ range u
  refine ⟨F,inter_subset_right,?_,?_⟩
  · intro t
    by_cases ht : t < 2*u
    · exact (ways_mono inter_subset_left inter_subset_left _).trans (hs _ (mem_range.mpr ht)).1
    have he : solutions F F t = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ⟨x,y⟩ hz
      obtain ⟨⟨hx,hy⟩,he⟩ := mem_solutions.mp hz
      have hh := mem_range.mp (mem_inter.mp hx).2
      have hh' := mem_range.mp (mem_inter.mp hy).2
      dsimp only at hh hh' he
      omega
    simp [ways,he]
  intro v hv
  cases v with
  | zero => simp [holes]
  | succ v =>
    refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans
      (hs v (mem_range.mpr (by omega))).2
    intro t ht
    obtain ⟨hl,hn⟩ := mem_sdiff.mp ht
    refine mem_sdiff.mpr ⟨hl,fun hm => hn ?_⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_support.mp hm
    have := mem_range.mp hl
    exact mem_support.mpr ⟨x,mem_inter.mpr ⟨hx,mem_range.mpr (by omega)⟩,
      y,mem_inter.mpr ⟨hy,mem_range.mpr (by omega)⟩,rfl⟩

end Erdos749.Grove
