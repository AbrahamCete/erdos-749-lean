import Erdos749.EnvelopeList

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Envelope

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {g p l t z y x L K : ℕ} {I : Finset ℕ} {P : Finset Pair} {f φ : ℕ → ℕ}

/-! The address of a stored copy depends on the earlier choices.
The index of the template can nevertheless be recovered from it
whenever the template is nonempty. -/

variable (f : ℕ → ℕ)

lemma position (i : ℕ) {F : Finset ℕ} (h : Prepared reserved 4 F) :
    ∃ n w : ℕ, 0 ≤ w ∧ (∀ x ∈ F, x < w) ∧ (∀ x ∈ listed f i, x ≤ n) ∧
      (∀ y ∈ reflected (listed f i) n, 3*w ≤ y ∧ y < 4*w) ∧
      Prepared reserved 4 (F ∪ reflected (listed f i) n) :=
  Prepared.position reserved_room (le_refl 4) h 0 (listed_ok f i).1

def stack : ℕ → {F : Finset ℕ // Prepared reserved 4 F}
  | 0 => ⟨∅,init _ _⟩
  | i+1 =>
    let P := stack i
    let h := position f i P.property
    ⟨P.val ∪ reflected (listed f i) h.choose,h.choose_spec.choose_spec.2.2.2.2⟩

def pile (i : ℕ) := (stack f i).val

def address (i : ℕ) := (position f i (stack f i).property).choose

def copy (T : Finset ℕ) := reflected T (address f (Encodable.encode T))

def host := total (pile f)

lemma pile_step (i : ℕ) : pile f (i+1) =
    pile f i ∪ reflected (listed f i) (address f i) := rfl

lemma placement (i : ℕ) :
    ∃ w, (∀ x ∈ pile f i, x < w) ∧ (∀ x ∈ listed f i, x ≤ address f i) ∧
      ∀ y ∈ reflected (listed f i) (address f i), 3*w ≤ y ∧ y < 4*w := by
  obtain ⟨w,_,h₁,h₂,h₃,_⟩ := (position f i (stack f i).property).choose_spec
  exact ⟨w,h₁,h₂,h₃⟩

lemma monotone : Monotone (pile f) :=
  monotone_nat_of_le_succ (fun i => by rw [pile_step]; exact subset_union_left)

lemma host_cap : ∀ n : ℕ, sumRep (host f) n ≤ 4 :=
  total_cap (monotone f) (fun i => (stack f i).property.cap)

lemma host_oriented : oriented reserved (host f) :=
  total_oriented (monotone f) (fun i => (stack f i).property.orient)

lemma stores (ht : allowed f T) : hosts (host f) T := by
  let i := Encodable.encode T
  have he : T = listed f i := (found ht).symm
  obtain ⟨w,_,hl,_⟩ := placement f i
  refine ⟨address f i,fun x hx => ⟨hl x (he ▸ hx),i+1,?_⟩⟩
  rw [pile_step]
  exact mem_union_right _ (mem_image_of_mem _ (show x ∈ listed f i from he ▸ hx))

end Erdos749.Trap.Envelope
