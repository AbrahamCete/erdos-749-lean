import Erdos749.LarchReserve

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Larch
open Fjord Trellis Harbor Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D H J K L M N R T W : ℕ}

/-! Each active cluster has one common low digit. Its selector sees all
occupied earlier clusters at once, not one test per earlier scale. -/

variable {F G : Calendar} {o j : ℕ → ℕ} {S I : Set ℕ}

abbrev CardAt (C a : ℕ) := {P : Finset (Word a) // Deck C P}

def rollup (G : Calendar) (o : ℕ → ℕ) (Q : ∀ a, CardAt C a) : Calendar :=
  fun i => if o i = 0 then G i else Fjord.join (Q (o i)).val (G (i-o i)) (fun _ => 0)

def Valid (D : ℕ) (G : Calendar) := ∀ n : ℕ, Tile D n (G n)

lemma rollup_valid (hG : Valid D G) (hC : 1 ≤ C) (ho : ∀ i, o i ≤ i)
    (Q : ∀ a, CardAt C a) : Valid (C*D) (rollup G o Q) := by
  intro i
  unfold rollup
  split
  · exact (hG _).mono (Nat.le_mul_of_pos_left _ hC)
  · rename_i h
    have hu := join_tile (σ:=fun _ => 0) (Q (o i)).property (hG (i-o i))
      (by omega) (by intros; positivity)
    rwa [Nat.add_sub_of_le (ho i)] at hu

lemma rollup_copy (ho : ∀ i, o i ≤ i) (G : Calendar)
    {Q Q' : ∀ a, CardAt C a} (he : ∀ i < a, Q i = Q' i) (hb : b ≤ a) :
    past (rollup G o Q) (range b) = past (rollup G o Q') (range b) := by
  apply biUnion_congr rfl
  intro i hi
  rw [rollup,rollup,he (o i) ((ho _).trans_lt ((mem_range.mp hi).trans_le hb))]

lemma defaults (h : Supply C) : Nonempty (∀ a, CardAt C a) := by
  have hh (a : ℕ) : ∃ P : Finset (Word a), Deck C P := by
    obtain ⟨P,hP,_⟩ := h.provide (H:=1) (b:=0) (j:=0) le_rfl (∅ : Finset (Word a))
      (by simp) (Nat.zero_le _) (Nat.zero_le _)
    exact ⟨P,hP⟩
  exact ⟨fun a => ⟨_,(hh a).choose_spec⟩⟩

lemma weave {X : ℕ → Type} (x : ∀ a, X a)
    (f : ∀ a : ℕ, ((i : ℕ) → X i) → X a) :
    ∃ Q : ∀ a, X a, ∀ a, ∃ U : ∀ i, X i, (∀ i < a, Q i = U i) ∧ Q a = f a U := by
  let g (a : ℕ) (u : ∀ i < a, X i) := f a (fun i => if hi : i < a then u i hi else x i)
  let Q := Nat.strongRec (motive:=X) g
  refine ⟨Q,fun a => ⟨(fun i => if _ : i < a then Q i else x i),fun i hi => ?_,?_⟩⟩
  · simp [hi]
  · exact Nat.strongRec_eq (motive:=X) g a

theorem select (h : Supply C) (hD : 1 ≤ D) (hG : Valid D G)
    (ho : ∀ i, o i ≤ i) (hj : ∀ a, j a ≤ a/5000) :
    ∃ Q : ∀ a, CardAt C a, ∀ a,
      Bound (Q a).val (residues a (past (rollup G o Q) (range (a-j a))))
        (C*reserve (C*D)*toll a (j a)) := by
  have hsel (a : ℕ) (U : ∀ a, CardAt C a) : ∃ P : CardAt C a,
      Bound P.val (residues a (past (rollup G o U) (range (a-j a))))
        (C*reserve (C*D)*toll a (j a)) := by
    have hr : Ready (C*D) (a-j a) (rollup G o U) := fun i _ =>
      rollup_valid hG h.pos ho U i
    have hu := (hj a).trans (Nat.div_le_self ..)
    obtain ⟨P,hP,ht⟩ := h.provide (Nat.mul_pos h.pos hD)
      (residues a (past (rollup G o U) (range (a-j a))))
      (card_image_le.trans (hr.volume (fun _ hi => mem_range.mp hi))) (hj a)
      (Nat.sub_add_cancel hu).le
    exact ⟨⟨P,hP⟩,ht⟩
  choose f hf using hsel
  obtain ⟨Q,hQ⟩ := weave (X:=CardAt C) (defaults h).some f
  refine ⟨Q,fun a => ?_⟩
  obtain ⟨U,he,hu⟩ := hQ a
  rw [rollup_copy ho G he (Nat.sub_le ..),hu]
  exact hf a U

end Erdos749.Larch
