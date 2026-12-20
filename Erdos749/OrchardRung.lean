import Erdos749.OrchardTape

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {p n b d r : ℕ} [Fact p.Prime]

def Dyad (d : ℕ) := ∃ i : ℕ, d = 2 ^ i

theorem Dyad.pos (h : Dyad d) : 0 < d := by obtain ⟨i, rfl⟩ := h; positivity

theorem Dyad.dvd (ha : Dyad d) (hb : Dyad b) (h : d ≤ b) : d ∣ b := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  exact Nat.pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h)

lemma dyad_one : Dyad 1 := ⟨0, by simp⟩

private theorem rung_exists (hn : 1 < n) :
    ∃ d : ℕ, Dyad d ∧ d ∣ n ∧ d < n ∧ ∀ b, Dyad b → b ∣ n → b < n → b ∣ d := by
  let S := (range n).filter fun b => Dyad b ∧ b ∣ n
  have hs : S.Nonempty :=
    ⟨1, mem_filter.mpr ⟨mem_range.mpr hn, dyad_one, one_dvd _⟩⟩
  have h := mem_filter.mp (max'_mem S hs)
  exact ⟨_, h.2.1, h.2.2, mem_range.mp h.1, fun b hb hd he =>
    hb.dvd h.2.1 (le_max' S b (mem_filter.mpr ⟨mem_range.mpr he, hb, hd⟩))⟩

/-- Largest proper dyadic divisor; the last step can have odd index. -/
def rung (n : ℕ) := if h : 1 < n then (rung_exists h).choose else 1

theorem rung_prop (hn : 1 < n) :
    Dyad (rung n) ∧ rung n ∣ n ∧ rung n < n ∧
      ∀ b, Dyad b → b ∣ n → b < n → b ∣ rung n := by
  rw [rung, dite_eq_left hn]
  exact (rung_exists hn).choose_spec

theorem rung_pos (n : ℕ) : 0 < rung n := by
  by_cases hn : 1 < n
  · exact (rung_prop hn).1.pos
  · simp [rung, hn]

theorem rung_mul (hn : 1 < n) : rung n * (n / rung n) = n :=
  Nat.mul_div_cancel' (rung_prop hn).2.1

theorem multiple {a b k : ℕ} (h : k < b) : a * k + a ≤ a * b :=
  by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h

private theorem columns_exist (p : ℕ) [Fact p.Prime] (hn : 1 < n) :
    ∃ c : Fin (n / rung n) → Sky p, (∀ i, c i ∈ cell p n) ∧
      ∀ x ∈ cell p n, ∃ t : Fin (n / rung n) → cell p (rung n),
        ∑ i, c i * (t i : Sky p) = x := by
  have h := spanning p (rung_pos n)
    (Nat.div_pos (rung_prop hn).2.2.1.le (rung_pos n))
  rwa [rung_mul hn] at h

def column (p n : ℕ) [Fact p.Prime] : Fin (n / rung n) → Sky p :=
  if h : 1 < n then (columns_exist p h).choose else 0

lemma column_prop (p : ℕ) [Fact p.Prime] (hn : 1 < n) :
    (∀ i, column p n i ∈ cell p n) ∧ ∀ x ∈ cell p n,
      ∃ t : Fin (n / rung n) → cell p (rung n), ∑ i, column p n i * (t i : Sky p) = x := by
  rw [column, dite_eq_left hn]
  exact (columns_exist p hn).choose_spec

def read (n : ℕ) (x : Tape p) : Sky p :=
  if _h : 1 < n then ∑ i : Fin (n / rung n),
    column p n i * read (rung n) (clip (rung n * i.val) (rung n) x)
  else if n = 0 then 0 else prime p (x 0)
termination_by n
decreasing_by exact (rung_prop _h).2.2.1

lemma read_step (hn : 1 < n) (x : Tape p) :
    read n x = ∑ i : Fin (n / rung n),
      column p n i * read (rung n) (clip (rung n * i.val) (rung n) x) := by
  rw [read, dite_eq_left hn]

@[simp] lemma read_zero (x : Tape p) : read 0 x = 0 := by rw [read]; simp
@[simp] lemma read_one (x : Tape p) : read 1 x = prime p (x 0) := by rw [read]; simp

end Erdos749.Orchard
