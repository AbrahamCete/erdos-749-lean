import Erdos749.FourthMatch

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Amp

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {K t J : ℕ} {V : Finset ℕ} {f : ℕ → ℕ}

/-!
Each packet is the union of two translates per layer. Follow every
translate as a separate colour across successive packets.
-/

abbrev Ink := ℕ × Bool

def inks (K : ℕ) : Finset Ink := range K ×ˢ univ

lemma ink_card (K : ℕ) : (inks K).card = 2*K := by simp [inks,mul_comm]

def pool (K : ℕ) (C : Ink → Finset ℕ) := (inks K).biUnion C

def start (F : Finset ℕ) (Q : ℕ) (i : Ink) :=
  (2+i.1)*Q + if i.2 then offset Q (support F) i.1 else 0

def deposit (F : Finset ℕ) (Q : ℕ) (i : Ink) := translate F (start F Q i)

lemma start_ge (F : Finset ℕ) (Q : ℕ) (i : Ink) : 2*Q ≤ start F Q i := by
  exact (Nat.mul_le_mul_right Q (by omega : 2 ≤ 2+i.1)).trans (Nat.le_add_right _ _)

lemma pool_deposit (F : Finset ℕ) (Q K : ℕ) :
    pool K (deposit F Q) = packet F Q K := by
  ext x
  simp only [pool,inks,mem_biUnion,mem_product,mem_univ,and_true,Prod.exists,
    packet,layer,mem_union]
  constructor
  · rintro ⟨j,b,hj,h⟩
    refine ⟨j,hj,?_⟩
    cases b
    · exact Or.inl (by simpa [deposit,start] using h)
    · exact Or.inr (by simpa [deposit,start] using h)
  · rintro ⟨j,hj,h|h⟩
    · exact ⟨j,false,hj,by simpa [deposit,start] using h⟩
    · exact ⟨j,true,hj,by simpa [deposit,start] using h⟩

def paint (C : Ink → Finset ℕ) (F : Finset ℕ) (Q : ℕ) (i : Ink) :=
  C i ∪ deposit F Q i

lemma pool_paint (C : Ink → Finset ℕ) (F : Finset ℕ) (Q K : ℕ) :
    pool K (paint C F Q) = pool K C ∪ packet F Q K := by
  rw [← pool_deposit]
  ext
  simp only [pool,paint,mem_union,mem_biUnion,and_or_left,exists_or]

lemma ink_sub {C : Ink → Finset ℕ} {i : Ink} (h : i ∈ inks K) : C i ⊆ pool K C :=
  fun _ hx => mem_biUnion.mpr ⟨i,h,hx⟩

def coloured (B : Set ℕ) (K : ℕ) :=
  ∃ C : Ink → Set ℕ, (∀ i ∈ inks K, ∀ n, sumRep (C i) n ≤ 2) ∧
    ∀ x ∈ B, ∃ i ∈ inks K, x ∈ C i

end Erdos749.Trap.Amp
