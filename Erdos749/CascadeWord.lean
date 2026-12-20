import Erdos749.CoupledBins

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade

/-! Short, zero-extended words. All alphabets and levels use this same
type so tails can be passed up the cascade without any reindexing. -/

abbrev Word := ℕ → ℕ
abbrev Link := Word × Word
abbrev Book := ℕ → Finset Word
abbrev Price := ℕ → ℕ → ℕ

def Short (k A : ℕ) (v : Word) : Prop :=
  (∀ i < k, v i < A) ∧ ∀ i, k ≤ i → v i = 0

def pad {k A : ℕ} (x : Fin k → Fin A) : Word :=
  fun i => if h : i < k then (x ⟨i,h⟩).val else 0

def box (k A : ℕ) := (univ : Finset (Fin k → Fin A)).image pad

variable {k l A B : ℕ} {u v : Word}

lemma pad_injective (k A) : Function.Injective (@pad k A) := by
  intro x y he
  funext i
  apply Fin.ext
  simpa [pad,i.isLt] using congrFun he i.val

lemma box_card (k A) : (box k A).card = A^k := by
  rw [box,card_image_of_injective _ (pad_injective _ _),card_univ]
  simp

lemma mem_box : v ∈ box k A ↔ Short k A v := by
  rw [box,mem_image]
  constructor
  · rintro ⟨x,_,rfl⟩
    exact ⟨fun i hi => by simp [pad,hi],fun i hi => by simp [pad,not_lt.mpr hi]⟩
  · intro h
    refine ⟨fun i => ⟨v i,h.1 _ i.isLt⟩,mem_univ _,?_⟩
    funext i
    by_cases hi : i < k
    · simp [pad,hi]
    · simp [pad,hi,h.2 i (by omega)]

lemma Short.eq (hu : Short k A u) (hv : Short k B v)
    (he : ∀ i < k, u i = v i) : u = v := by
  funext i
  by_cases hi : i < k
  · exact he _ hi
  · rw [hu.2 _ (by omega),hv.2 _ (by omega)]

lemma Short.mono (hu : Short k A u) (h : A ≤ B) : Short k B u :=
  ⟨fun i hi => (hu.1 i hi).trans_le h,hu.2⟩

lemma Short.add (hu : Short k A u) (hv : Short k B v) :
    Short k (A+B) (u+v) := by
  refine ⟨fun i hi => ?_,fun i hi => ?_⟩
  · exact add_lt_add (hu.1 _ hi) (hv.1 _ hi)
  · simp [hu.2 _ hi,hv.2 _ hi]

def Small (k b : ℕ) (S : Finset Word) := ∀ v ∈ S, Short k (2^b) v

def Aligned (l : ℕ) (x y : Link) := ∀ i < l, x.1 i+x.2 i = y.1 i+y.2 i

lemma Aligned.symm {x y : Link} (h : Aligned l x y) : Aligned l y x := fun i hi => (h i hi).symm

lemma Aligned.trans {x y z : Link} (h : Aligned l x y) (e : Aligned l y z) :
    Aligned l x z := fun i hi => (h i hi).trans (e i hi)

def join (A : ℕ) (x z : Word) : Word := fun i => x i+2*A*z i
def top (A : ℕ) (x : Word) : Word := fun i => x i % (2*A)
def rest (A : ℕ) (x : Word) : Word := fun i => x i / (2*A)

lemma top_join (hu : Short k A u) (v : Word) : top A (join A u v) = u := by
  funext i
  unfold top join
  rw [Nat.add_mul_mod_self_left]
  by_cases hi : i < k
  · exact Nat.mod_eq_of_lt (by have := hu.1 _ hi; omega)
  · simp [hu.2 i (by omega)]

lemma rest_join (ha : 0 < A) (hu : Short k A u) (v : Word) :
    rest A (join A u v) = v := by
  funext i
  unfold rest join
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt, zero_add]
  by_cases hi : i < k
  · have := hu.1 _ hi; omega
  · rw [hu.2 _ (by omega)]; omega

lemma join_short {h b : ℕ} (hu : Short k (2^h) u) (hv : Short k (2*2^b) v) :
    Short k (2^(h+b+2)) (join (2^h) u v) := by
  refine ⟨fun i hi => ?_,fun i hi => ?_⟩
  · have h₁ := hu.1 _ hi
    have h₂ := Nat.mul_le_mul_left (2*2^h) (hv.1 _ hi)
    rw [pow_add,pow_add,join]
    nlinarith
  · simp [join,hu.2 _ hi,hv.2 _ hi]

end Erdos749.Cascade
