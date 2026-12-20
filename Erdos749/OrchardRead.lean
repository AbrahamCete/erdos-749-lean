import Erdos749.OrchardRung

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {p n b d r : ℕ} [Fact p.Prime]

lemma read_add (n : ℕ) (x y : Tape p) : read n (x + y) = read n x + read n y := by
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    by_cases hn : 1 < n
    · rw [read_step hn, read_step hn, read_step hn, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by
        rw [clip_add, ih _ (rung_prop hn).2.2.1, mul_add]
    interval_cases n <;> simp

@[simp] lemma read_nil (n : ℕ) : read n (0 : Tape p) = 0 := by
  simpa using read_add n (0 : Tape p) 0

lemma read_sub (n : ℕ) (x y : Tape p) : read n (x - y) = read n x - read n y := by
  rw [eq_sub_iff_add_eq, ← read_add, sub_add_cancel]

lemma read_clip (n : ℕ) (x : Tape p) : read n (clip 0 n x) = read n x := by
  by_cases hn : 1 < n
  · rw [read_step hn, read_step hn]
    refine sum_congr rfl fun i _ => ?_
    have h := multiple (a := rung n) i.isLt
    rw [rung_mul hn] at h
    rw [clip_clip x h, zero_add]
  interval_cases n
  · simp
  · rw [read_one, read_one, clip_at _ _ (by decide : 0 < 1), zero_add]

lemma read_mem (n : ℕ) (x : Tape p) : read n x ∈ cell p n := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hn : 1 < n
    · rw [read_step hn]
      apply Subfield.sum_mem
      exact fun i _ => (cell p n).mul_mem ((column_prop p hn).1 i)
        (cell_grow (rung_prop hn).2.1 (ih _ (rung_prop hn).2.2.1 _))
    interval_cases n
    · simp
    · rw [read_one]; exact in_cell.mpr (prime_fixed _)

lemma read_onto (hn : 0 < n) {y : Sky p} (hy : y ∈ cell p n) :
    ∃ x ∈ words p n, read n x = y := by
  induction n using Nat.strong_induction_on generalizing y with
  | h n ih =>
    by_cases h : 1 < n
    · obtain ⟨t, ht⟩ := (column_prop p h).2 y hy
      choose X hX he using fun i => ih _ (rung_prop h).2.2.1 (rung_pos n) (t i).property
      refine ⟨join (rung n) X, ?_, ?_⟩
      · simpa only [rung_mul h] using join_mem (rung_pos n) X
      · rw [read_step h, ← ht]
        exact sum_congr rfl fun i _ => by rw [clip_join (rung_pos n), read_clip, he]
    have hn' : n = 1 := by omega
    subst n
    obtain ⟨t, rfl⟩ := cell_one y hy
    exact ⟨clip 0 1 (fun _ => t), clip_mem _ _ _, by rw [read_clip, read_one]⟩

lemma read_inj (hn : 0 < n) {x y : Tape p} (hx : x ∈ words p n) (hy : y ∈ words p n)
    (h : read n x = read n y) : x = y := by
  obtain ⟨fi, hc⟩ := cell_size p hn
  let f : words p n → cell p n := fun x => ⟨read n x, read_mem _ _⟩
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨u, hu, he⟩ := read_onto hn z.property
    exact ⟨⟨u, hu⟩, Subtype.ext he⟩
  obtain ⟨e⟩ : Nonempty (words p n ≃ cell p n) := Finite.card_eq.mp
    (by rw [Nat.card_eq_fintype_card, Fintype.card_coe, words_card, hc])
  exact congrArg Subtype.val ((Finite.injective_iff_surjective_of_equiv e).mpr hs
    (show f ⟨x, hx⟩ = f ⟨y, hy⟩ from Subtype.ext h))

lemma read_iff {x y : Tape p} : read n x = read n y ↔ ∀ i < n, x i = y i := by
  by_cases hn : 0 < n
  · rw [← read_clip n x, ← read_clip n y]
    constructor
    · intro h
      simpa using clip_eq.mp (read_inj hn (clip_mem _ _ _) (clip_mem _ _ _) h)
    · intro h
      exact congrArg _ (clip_eq.mpr (by simpa using h))
  simp [Nat.eq_zero_of_not_pos hn]

def write (n : ℕ) (x : Sky p) : Tape p :=
  if h : 0 < n ∧ x ∈ cell p n then (read_onto h.1 h.2).choose else 0

lemma write_mem (n : ℕ) (x : Sky p) : write n x ∈ words p n := by
  unfold write
  split_ifs with h
  · exact (read_onto h.1 h.2).choose_spec.1
  · simp

lemma read_write (hn : 0 < n) {x : Sky p} (h : x ∈ cell p n) : read n (write n x) = x := by
  rw [write, dite_eq_left (And.intro hn h)]
  exact (read_onto hn h).choose_spec.2

end Erdos749.Orchard
