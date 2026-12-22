import Erdos749.DeltaLayer

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Delta
open Orchard
open Trellis (mixed Bound meet mem_meet)
open Page (Covers)

variable {p n m q k d r i j N M : ℕ} [Fact p.Prime]

/-! Arbitrary triangular changes of origin in the two arms. The
shift at each new place may see the entire previous residue. -/

variable {G : Type} [AddCommGroup G]
variable {A B : Finset G}

def slides (A : Finset G) (a : G) := A.image fun x => x+a

lemma slides_size (A : Finset G) (a : G) : (slides A a).card = A.card :=
  card_image_of_injective _ fun _ _ h => add_right_cancel h

lemma slides_mem {a x : G} : x ∈ slides A a ↔ x-a ∈ A := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    simpa using hy
  intro h; exact mem_image.mpr ⟨_,h,sub_add_cancel ..⟩

lemma slides_bound (h : Bound A B k) (a b : G) : Bound (slides A a) (slides B b) k := by
  intro z
  refine le_trans ?_ (h (z-a-b))
  apply card_le_card_of_injOn (fun x => x-a)
  · intro x hx
    obtain ⟨hl,hr⟩ := mem_meet.mp hx
    refine mem_meet.mpr ⟨slides_mem.mp hl,?_⟩
    rw [show z-a-b-(x-a) = z-x-b by abel]
    exact slides_mem.mp hr
  exact fun _ _ _ _ he => sub_left_inj.mp he

lemma slides_cover (h : Covers A B) (a b : G) : Covers (slides A a) (slides B b) := by
  intro z
  obtain ⟨x,hx,y,hy,he⟩ := h (z-a-b)
  exact ⟨x+a,mem_image.mpr ⟨x,hx,rfl⟩,y+b,mem_image.mpr ⟨y,hy,rfl⟩,by
    rw [show x+a+(y+b) = x+y+a+b by abel,he]; abel⟩

variable [NeZero M] [NeZero N]
variable {D E : Finset (ZMod M)} {U V : Finset (ZMod N)}

def strip (D : Finset (ZMod M)) (U : Finset (ZMod N)) (f : ZMod M → ZMod N) :=
  layer D fun x => slides U (f x)

lemma strip_size (f : ZMod M → ZMod N) : (strip D U f).card = D.card * U.card := by
  simp [strip,layer_size,slides_size]

theorem Arms.strip (h : Arms D E k) (h' : Arms U V d) (f g : ZMod M → ZMod N) :
    Arms (strip D U f) (strip E V g) (k*d) :=
  ⟨layer_cover h.cover (fun _ _ _ _ => slides_cover h'.cover _ _),
   layer_bound h.mixed (fun _ _ _ _ => slides_bound h'.mixed _ _),
   layer_bound h.left (fun _ _ _ _ => slides_bound h'.left _ _),
   layer_bound h.right (fun _ _ _ _ => slides_bound h'.right _ _)⟩

def stack (U : Finset (ZMod M)) (f : ∀ i : ℕ, ZMod (M^i) → ZMod M) :
    ∀ d : ℕ, Finset (ZMod (M^d))
  | 0 => {0}
  | d+1 => strip (stack U f d) U (f d)

lemma stack_size (f : ∀ i : ℕ, ZMod (M^i) → ZMod M) (d : ℕ) :
    (stack D f d).card = D.card^d := by
  induction d with
  | zero => rw [stack,card_singleton,pow_zero]
  | succ d ih =>
    change (strip (stack D f d) D (f d)).card = _
    rw [strip_size,ih,pow_succ]

theorem Arms.stack (h : Arms D E k) (f g : ∀ i : ℕ, ZMod (M^i) → ZMod M) (d : ℕ) :
    Arms (stack D f d) (stack E g d) (k^d) := by
  induction d with
  | zero =>
    have hh : Bound ({0} : Finset (ZMod (M^0))) {0} (k^0) := by
      intro z
      have hs : meet ({0} : Finset (ZMod (M^0))) {0} z ⊆ {0} := fun _ h => (mem_meet.mp h).1
      exact (card_le_card hs).trans (by rw [card_singleton,pow_zero])
    rw [Delta.stack,Delta.stack]
    refine ⟨?_,hh,hh,hh⟩
    rw [pow_zero]
    intro z; exact ⟨0,mem_singleton_self _,0,mem_singleton_self _,Subsingleton.elim _ _⟩
  | succ d ih =>
    rw [pow_succ k]
    exact ih.strip h (f d) (g d)

end Erdos749.Delta
