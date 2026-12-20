import Erdos749.PackedSquare

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Packed

/-! A descending list certificate can check either side of an order
statistic inequality, without iterating through the whole horizon. -/

def shape (P : ℕ → ℕ → Bool) : List ℕ → ℕ → ℕ → Bool
  | [], i, _ => i == 0
  | _::_, 0, _ => false
  | x::xs, i+1, N => decide (x < N) && P i x && shape P xs i x

def early (i x : ℕ) := decide (x ≤ i^2)
def late (k i x : ℕ) := decide (k*(i+1) ≤ x+1)
def anyPoint (_i _x : ℕ) := true

variable {P : ℕ → ℕ → Bool} {i N k n : ℕ} {x : ℕ} {xs : List ℕ}

lemma head (h : shape P (x::xs) (i+1) N = true) :
    x < N ∧ P i x = true ∧ shape P xs i x = true := by
  simpa only [shape,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h

lemma ordered (h : shape P xs i N = true) :
    xs.Nodup ∧ xs.toFinset ⊆ range N ∧ xs.toFinset.card = i := by
  induction xs generalizing i N with
  | nil => simp [shape] at h; simp [h]
  | cons x xs ih =>
    cases i with
    | zero => simp [shape] at h
    | succ i =>
      obtain ⟨hl,_,ht⟩ := head h
      obtain ⟨hd,hx,hc⟩ := ih ht
      have hn : x ∉ xs.toFinset := fun hh => lt_irrefl _ (mem_range.mp (hx hh))
      rw [List.nodup_cons, List.toFinset_cons]
      refine ⟨⟨fun hm => hn (List.mem_toFinset.mpr hm),hd⟩,?_,?_⟩
      · exact insert_subset (mem_range.mpr hl) (hx.trans (range_mono hl.le))
      · rw [card_insert_of_notMem hn, hc]

lemma all_lt {F : Finset ℕ} (h : F ⊆ range n) : F.filter (· < n) = F :=
  filter_true_of_mem (fun _ hx => mem_range.mp (h hx))

lemma omitFirst (h : n ≤ x) :
    (x::xs).toFinset.filter (· < n) = xs.toFinset.filter (· < n) := by
  rw [List.toFinset_cons,filter_insert]
  simp [not_lt.mpr h]

lemma enough (h : shape early xs i N = true) (hn : n ≤ i^2) :
    n ≤ (xs.toFinset.filter (· < n)).card^2 := by
  induction xs generalizing i N with
  | nil => simp [shape] at h; simpa [h] using hn
  | cons x xs ih =>
    cases i with
    | zero => simp [shape] at h
    | succ i =>
      obtain ⟨_,he,ht⟩ := head h
      by_cases hl : n ≤ x
      · rw [omitFirst hl]
        exact ih ht (hl.trans (of_decide_eq_true he))
      · have hall : (x::xs).toFinset ⊆ range n := by
          rw [List.toFinset_cons]
          exact insert_subset (mem_range.mpr (by omega))
            ((ordered ht).2.1.trans (range_mono (by omega)))
        rw [all_lt hall, (ordered h).2.2]
        exact hn

lemma sparse (h : shape (late k) xs i N = true) :
    k * (xs.toFinset.filter (· < n)).card ≤ n := by
  induction xs generalizing i N with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp [shape] at h
    | succ i =>
      obtain ⟨_,he,ht⟩ := head h
      by_cases hl : n ≤ x
      · rw [omitFirst hl]
        exact ih ht
      · apply (Nat.mul_le_mul_left k (card_filter_le _ _)).trans
        rw [(ordered h).2.2]
        exact (of_decide_eq_true he : k*(i+1) ≤ x+1).trans (by omega)

end Erdos749.Packed
