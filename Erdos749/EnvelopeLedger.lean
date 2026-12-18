import Erdos749.EnvelopeStack

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Envelope

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {g p l t z y x L K : ℕ} {I : Finset ℕ} {P : Finset Pair} {f φ : ℕ → ℕ}

/-! Every short pair is either low down or confined to the copy
of a template from a small drawer. This argument also bounds pairs
arbitrarily far out in the infinite host. -/

def ledger (f : ℕ → ℕ) (N : ℕ) : Finset Pair :=
  (range (2*N) ×ˢ range (2*N)) ∪
    (drawer N (f N)).biUnion fun T => copy f T ×ˢ copy f T

lemma within (hf : Monotone f) (ht : ∀ x ∈ listed f i, x ≤ address f i)
    (hx : x ∈ reflected (listed f i) (address f i))
    (hy : y ∈ reflected (listed f i) (address f i))
    (hne : x ≠ y) (ha : x < y+N) (hb : y < x+N) :
    (x,y) ∈ ledger f N := by
  obtain ⟨a,hal,he⟩ := mem_image.mp hx
  obtain ⟨b,hbl,he'⟩ := mem_image.mp hy
  have := ht a hal
  have := ht b hbl
  have hu : listed f i ∈ drawer N (f N) := by
    rcases lt_or_ge a b with h|h
    · exact drawer_mem hf (listed_ok f i) hal hbl h (by omega)
    · exact drawer_mem hf (listed_ok f i) hbl hal (by omega) (by omega)
  refine mem_union_right _ (mem_biUnion.mpr ⟨_,hu,?_⟩)
  unfold copy
  rw [index ⟨_,hal⟩]
  exact mem_product.mpr ⟨hx,hy⟩

lemma captured (hf : Monotone f) (h : x ≠ y) (ha : x < y+N) (hb : y < x+N)
    (hx : x ∈ pile f i) (hy : y ∈ pile f i) : (x,y) ∈ ledger f N := by
  induction i with
  | zero => exact (notMem_empty x hx).elim
  | succ i ih =>
    obtain ⟨w,hh,ht,hu⟩ := placement f i
    rw [pile_step] at hx hy
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact ih hx hy
    · have := hh _ hx
      have := hu _ hy
      exact mem_union_left _ (mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩)
    · have := hu _ hx
      have := hh _ hy
      exact mem_union_left _ (mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩)
    · exact within hf ht hx hy h ha hb

lemma contains (hf : Monotone f) (hp : ∀ v ∈ P, Partner.near (host f) N v) :
    P ⊆ ledger f N := by
  intro v hv
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩,h,h₁,h₂⟩ := hp _ hv
  exact captured hf h h₁ h₂ (monotone f (Nat.le_add_right i j) hi)
    (monotone f (Nat.le_add_left j i) hj)

end Erdos749.Trap.Envelope
