import Erdos749.ClusterBuild

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Packets.Clusters

variable {h K : ℕ}

/-!
Embed one cluster after another in a single infinite set. The guard
radius at step j grows faster than j times the old population squared,
so the resulting lower density can also be evaluated.
-/

def Scalable (h K : ℕ) (f : ℕ → ℕ) :=
  ∀ R : ℕ, ∃ X ≥ R, threshold h K < f X ∧ ready K (f X) R < X

def size (D : Finset ℕ) := D.card^2 + (∑ a ∈ D, a) + 7
def guardAt (D : Finset ℕ) (j : ℕ) := (j+1) * size D

lemma size_le (D : Finset ℕ) (j : ℕ) : size D ≤ guardAt D j :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

lemma guard_big (D : Finset ℕ) (j : ℕ) : 7 ≤ guardAt D j :=
  le_trans (by unfold size; omega) (size_le D j)

lemma guard_time (D : Finset ℕ) (j : ℕ) : j < guardAt D j :=
  Nat.le_mul_of_pos_right (j+1) (by unfold size; omega)

lemma guard_contains (D : Finset ℕ) (j : ℕ) : D ⊆ range (guardAt D j) := by
  intro a ha
  have hh : a ≤ ∑ a ∈ D, a := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) ha
  exact mem_range.mpr (lt_of_lt_of_le (by unfold size; omega) (size_le D j))

lemma guard_mono {D E : Finset ℕ} {j k : ℕ} (h : D ⊆ E) (hj : j ≤ k) :
    guardAt D j ≤ guardAt E k := by
  unfold guardAt size
  exact Nat.mul_le_mul (Nat.succ_le_succ hj) (Nat.add_le_add_right
    (Nat.add_le_add (Nat.pow_le_pow_left (card_le_card h) _)
      (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _))) _)

def Link (f : ℕ → ℕ) (h K j : ℕ) (D E : Finset ℕ) :=
  D ⊆ E ∧ (∀ a ∈ E, a < guardAt D j → a ∈ D) ∧
  ∃ X ≥ guardAt D j, threshold h K < f X ∧ Good h K X (f X) E

variable {f : ℕ → ℕ}

theorem advance (hh : 0 < h) (hf : Scalable h K f) (j : ℕ)
    (D : {S // Capped h K S}) :
    ∃ E : {S // Capped h K S}, Link f h K j D E := by
  let R := guardAt D j
  obtain ⟨X,hx,hy,hr⟩ := hf R
  obtain ⟨E,he,hb,hc,hg⟩ :=
    extend hh hy (guard_big D j) hr (guard_contains D j) D.property
  exact ⟨⟨E,hc⟩,he,fun a ha hl => hb a ha (by omega),X,hx,hy,hg⟩

def node (hh : 0 < h) (hf : Scalable h K f) : ℕ → {S // Capped h K S}
  | 0 => ⟨∅,empty_capped _ _⟩
  | j+1 => (advance hh hf j (node hh hf j)).choose

def part (hh : 0 < h) (hf : Scalable h K f) (j : ℕ) := (node hh hf j).val

lemma link (hh : 0 < h) (hf : Scalable h K f) (j : ℕ) :
    Link f h K j (part hh hf j) (part hh hf (j+1)) :=
  (advance hh hf j (node hh hf j)).choose_spec

lemma part_mono (hh : 0 < h) (hf : Scalable h K f) : Monotone (part hh hf) :=
  monotone_nat_of_le_succ (fun j => (link hh hf j).1)

def allParts (hh : 0 < h) (hf : Scalable h K f) := {a | ∃ j, a ∈ part hh hf j}

lemma freeze (hh : 0 < h) (hf : Scalable h K f) (j : ℕ) {n : ℕ}
    (hn : n ≤ guardAt (part hh hf j) j) : box (allParts hh hf) n ⊆ part hh hf j := by
  intro a ha
  obtain ⟨hl,⟨i,hi⟩⟩ := mem_box.mp ha
  induction i with
  | zero => exact part_mono hh hf (Nat.zero_le j) hi
  | succ i ih =>
    by_cases h : i < j
    · exact part_mono hh hf h hi
    have hm := guard_mono (part_mono hh hf (not_lt.mp h)) (not_lt.mp h)
    exact ih ((link hh hf i).2.1 a hi ((hl.trans_le hn).trans_le hm))

theorem all_bound (hh : 0 < h) (hf : Scalable h K f) (n : ℕ) :
    sumRep (allParts hh hf) n ≤ ceiling h K := by
  have hb := freeze hh hf n (n := n+1) (guard_time _ _)
  have hc := (ways_mono hb hb n).trans ((node hh hf n).property n)
  have he : ways (box (allParts hh hf) (n+1)) (box (allParts hh hf) (n+1)) n =
      sumRep (allParts hh hf) n := Nat.cast_injective (R := ℝ)
    (reps_eq _ (Nat.lt_succ_self _))
  exact he ▸ hc

end Erdos749.Packets.Clusters
