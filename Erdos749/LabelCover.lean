import Erdos749.Threshold
import Erdos749.LabelFrequency

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Label

/-!
Finite unions, changing decompositions, and arbitrary overlap are
allowed. Components need only cover the prefix; even their values
outside the prefix do not matter.
-/

variable {α β : Type} {I : Finset α} {f : α → ℕ → β}
  {A F U X : Finset ℕ} {g i j r d s N b t : ℕ}

def coded (A : Finset ℕ) (g r : ℕ) :=
  ∃ (α β : Type) (I : Finset α) (f : α → ℕ → β), I.card = r ∧ Model A I f g

def cover (X : Finset ℕ) (g r d : ℕ) :=
  ∃ U : Finset (Finset ℕ), U.card ≤ d ∧ X ⊆ U.biUnion id ∧ ∀ F ∈ U, coded F g r

def localCodes (S : Set ℕ) (g r d : ℕ) :=
  ∀ M : ℕ, cover (box S M) g r d

lemma coded.one (hc : coded A g r) : cover A g r 1 := by
  refine ⟨{A},by simp,by simp,?_⟩
  simpa

lemma Model.coded (h : Model A I f g) : coded A g I.card :=
  ⟨α,β,I,f,rfl,h⟩

lemma cover.hot {U : Finset (Finset ℕ)} (hu : U.card ≤ d) (hx : X ⊆ U.biUnion id)
    (hi : hot X s i) : ∃ F ∈ U, hot F (s+d) i := by
  have hh : front X i ⊆ U.biUnion (fun F => front F i) := by
    intro x h
    obtain ⟨hx',hl⟩ := mem_inter.mp h
    obtain ⟨F,hF,hx⟩ := mem_biUnion.mp (hx hx')
    exact mem_biUnion.mpr ⟨F,hF,mem_inter.mpr ⟨hx,hl⟩⟩
  have h₁ := (card_le_card hh).trans card_biUnion_le
  have hd : U.card < 4^d := hu.trans_lt
    (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _))
  by_contra! h
  have ht : 4^(s+d)*(front X i).card ≤ U.card*4^i := by
    refine (Nat.mul_le_mul_left _ h₁).trans ?_
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _F ∈ U, 4^i := sum_le_sum fun F hF => le_of_not_ge (h _ hF)
      _ = _ := by rw [sum_const,smul_eq_mul]
  have hl := ht.trans_lt (Nat.mul_lt_mul_of_pos_right hd (by positivity))
  rw [add_comm s d,pow_add,mul_assoc] at hl
  exact hl.not_ge (Nat.mul_le_mul_left _ hi)

lemma cover.bound {a : ℕ} (h : cover X g r d) (s b N : ℕ) :
    b*(levels X s a N).card ≤ N+error g r (s+d) (b*(d+1)) := by
  obtain ⟨U,hu,hx,hc⟩ := h
  let V (F : Finset ℕ) := levels F (s+d) a N
  have h₁ : levels X s a N ⊆ U.biUnion V := by
    intro i hi
    obtain ⟨hl,hh⟩ := mem_filter.mp hi
    obtain ⟨F,hF,hf⟩ := cover.hot hu hx hh
    exact mem_biUnion.mpr ⟨F,hF,mem_filter.mpr ⟨hl,hf⟩⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos d)
  let e := error g r (s+d) (b*(d+1))
  calc
    _ = b*(d+1)*(levels X s a N).card := by rw [Nat.succ_eq_add_one]; ring
    _ ≤ b*(d+1)*(∑ F ∈ U, (V F).card) :=
      Nat.mul_le_mul_left _ ((card_le_card h₁).trans card_biUnion_le)
    _ = ∑ F ∈ U, b*(d+1)*(V F).card := by rw [Finset.mul_sum]
    _ ≤ ∑ _F ∈ U, (N+e) := by
      refine sum_le_sum ?_
      intro F hF
      obtain ⟨α,β,I,f,hi,h⟩ := hc F hF
      exact frequency _ _ _ _ _ _ hi h
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ (by omega)

def peaks (S : Set ℕ) (s a N : ℕ) :=
  (Ico a (a+N)).filter fun i => 4^i ≤ 4^s*(box S (16^i)).card

theorem sparse_peaks {S : Set ℕ} (h : localCodes S g r d) (s b a N : ℕ) :
    b*(peaks S s a N).card ≤ N+error g r (s+d) (b*(d+1)) := by
  let M := 16^(a+N)
  have he : peaks S s a N = levels (box S M) s a N := by
    refine filter_congr ?_
    intro i hi
    have hl : 16^i ≤ M := Nat.pow_le_pow_right (by decide) (mem_Ico.mp hi).2.le
    have hh : front (box S M) i = box S (16^i) := by
      ext x
      simp only [front,mem_inter,mem_range,mem_box]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans_le hl,h.2⟩,h.1⟩⟩
    rw [hot,hh]
  rw [he]
  exact (h M).bound s b N

end Erdos749.Label
