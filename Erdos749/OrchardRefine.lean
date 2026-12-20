import Erdos749.OrchardRead

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {p n b d r : ℕ} [Fact p.Prime]

def Blocks (p n d r : ℕ) [Fact p.Prime] : Prop :=
  ∃ c : Fin r → Sky p, ∀ x : Tape p,
    read n x = ∑ i, c i * read d (clip (d * i.val) d x)

lemma Blocks.refine {q : ℕ} (hn : 1 < n) (h : Blocks p (rung n) d q)
    (he : d * q = rung n) : Blocks p n d (n / rung n * q) := by
  obtain ⟨c, hc⟩ := h
  let f (z : Fin (n / rung n) × Fin q) := column p n z.1 * c z.2
  refine ⟨fun i => f (finProdFinEquiv.symm i), fun x => ?_⟩
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, read_step hn]
  refine sum_congr rfl fun i _ => ?_
  rw [hc, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hle : d * j.val + d ≤ rung n := (multiple j.isLt).trans he.le
  simp only [clip_clip x hle, Equiv.symm_apply_apply, finProdFinEquiv_apply_val]
  have hi : rung n * i.val + d * j.val = d * (j.val + q * i.val) := by
    rw [mul_add, ← mul_assoc, he, add_comm]
  rw [hi, ← mul_assoc]

theorem dyadic_coordinates (p : ℕ) [Fact p.Prime] (hd : Dyad d) (he : d * r = n)
    (hn : 0 < n) : Blocks p n d r := by
  induction n using Nat.strong_induction_on generalizing r with
  | h n ih =>
    have hdn : d ∣ n := ⟨r, he.symm⟩
    rcases (Nat.le_of_dvd hn hdn).eq_or_lt with h | h
    · subst d
      have : r = 1 := Nat.eq_of_mul_eq_mul_left hd.pos (he.trans (mul_one n).symm)
      subst r
      exact ⟨fun _ => 1, fun x => by simp [read_clip]⟩
    have hn' : 1 < n := lt_of_le_of_lt hd.pos h
    obtain ⟨q, hq⟩ := (rung_prop hn').2.2.2 d hd hdn h
    have hh := (ih _ (rung_prop hn').2.2.1 hq.symm (rung_pos n)).refine hn' hq.symm
    have hq' : n / rung n * q = r := by
      apply Nat.eq_of_mul_eq_mul_left hd.pos
      rw [mul_comm (n / rung n), ← mul_assoc, ← hq, rung_mul hn', he]
    rwa [hq'] at hh

def unit (d : ℕ) (i : ℕ) (x : Tape p) : Sky p := read d (clip (d * i) d x)

lemma unit_mem (d i : ℕ) (x : Tape p) : unit d i x ∈ cell p d := read_mem _ _

lemma unit_sub (d i : ℕ) (x y : Tape p) :
    unit d i (x - y) = unit d i x - unit d i y := by unfold unit; rw [clip_sub, read_sub]

lemma unit_add (d i : ℕ) (x y : Tape p) :
    unit d i (x + y) = unit d i x + unit d i y := by unfold unit; rw [clip_add, read_add]

lemma unit_clip {s a i : ℕ} {x : Tape p} (hi : d * i + d ≤ s) :
    unit d i (clip (d * a) s x) = unit d (a + i) x := by
  unfold unit
  rw [clip_clip x hi, mul_add]

lemma unit_iff {x y : Tape p} {i : ℕ} :
    unit d i x = unit d i y ↔ ∀ j < d, x (d * i + j) = y (d * i + j) := by
  rw [unit, unit, read_iff]
  exact ⟨fun h j hj => by simpa only [clip_at _ _ hj] using h j hj,
    fun h j hj => by rw [clip_at _ _ hj, clip_at _ _ hj, h j hj]⟩

end Erdos749.Orchard
