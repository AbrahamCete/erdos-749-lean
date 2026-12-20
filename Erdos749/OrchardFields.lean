import Erdos749.OrchardQuadratic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {p n b d r : ℕ} [Fact p.Prime]

abbrev Sky (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)

abbrev prime (p : ℕ) [Fact p.Prime] := algebraMap (ZMod p) (Sky p)

abbrev orbit (p : ℕ) [Fact p.Prime] (n : ℕ) := iterateFrobenius (Sky p) p n

/-- All the alphabets live in one algebraic closure. -/
def cell (p : ℕ) [Fact p.Prime] (n : ℕ) : Subfield (Sky p) :=
  (orbit p n).eqLocusField (RingHom.id _)

lemma in_cell {x : Sky p} : x ∈ cell p n ↔ orbit p n x = x := Iff.rfl

lemma cell_grow (h : d ∣ n) : cell p d ≤ cell p n := by
  rintro x hx
  obtain ⟨k, rfl⟩ := h
  rw [in_cell] at hx ⊢
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
    rw [Nat.mul_succ]
    change iterateFrobenius (Sky p) p _ x = _
    rw [iterateFrobenius_add, RingHom.comp_apply]
    exact (congrArg (orbit p (d * k)) hx).trans ih

@[simp] lemma prime_fixed (x : ZMod p) : orbit p n (prime p x) = prime p x := by
  apply in_cell.mp
  apply cell_grow (one_dvd n)
  rw [in_cell, orbit, iterateFrobenius_def, pow_one, ← map_pow]
  exact congrArg (prime p) (by simp)

lemma cell_size (p : ℕ) [Fact p.Prime] (hn : 0 < n) :
    Finite (cell p n) ∧ Nat.card (cell p n) = p ^ n := by
  let P := Polynomial.X ^ (p ^ n) - Polynomial.X (R := Sky p)
  have hp : 1 < p ^ n := one_lt_pow₀ (Fact.out : p.Prime).one_lt hn.ne'
  have he : P.natDegree = p ^ n := by
    unfold P
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
    simpa
  have hnz : P ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at he
    omega
  have hr (x : cell p n) : (x : Sky p) ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hnz]
    simp only [Polynomial.IsRoot, P, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, sub_eq_zero]
    exact in_cell.mp x.property
  let j : cell p n → P.roots.toFinset := fun x => ⟨x, hr x⟩
  have hj : Function.Injective j := fun _ _ h =>
    Subtype.ext (congrArg (fun y : P.roots.toFinset => y.1) h)
  have : Finite (cell p n) := Finite.of_injective _ hj
  refine ⟨inferInstance, le_antisymm ?_ ?_⟩
  · apply (Nat.card_le_card_of_injective _ hj).trans
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans he.le)
  let φ : GaloisField p n →ₐ[ZMod p] Sky p := IsAlgClosed.lift
  let := Fintype.ofFinite (GaloisField p n)
  have hφ (x : GaloisField p n) : φ x ∈ cell p n := by
    rw [in_cell, orbit, iterateFrobenius_def, ← map_pow,
      ← GaloisField.card p n hn.ne', Nat.card_eq_fintype_card, FiniteField.pow_card]
  rw [← GaloisField.card p n hn.ne']
  exact Nat.card_le_card_of_injective (fun x => (⟨φ x, hφ x⟩ : cell p n))
    fun _ _ h => φ.injective (congrArg Subtype.val h)

lemma cell_one (x : Sky p) (hx : x ∈ cell p 1) : ∃ t, prime p t = x := by
  let j : ZMod p → cell p 1 := fun t => ⟨prime p t, in_cell.mpr (prime_fixed t)⟩
  have hj : Function.Injective j := fun _ _ h => (prime p).injective (congrArg Subtype.val h)
  obtain ⟨fi, hc⟩ := cell_size p (show 0 < 1 by decide)
  obtain ⟨e⟩ : Nonempty (ZMod p ≃ cell p 1) := Finite.card_eq.mp
    (by simpa [Nat.card_eq_fintype_card, ZMod.card] using hc.symm)
  have hs : Function.Surjective j := (Finite.injective_iff_surjective_of_equiv e).mp hj
  obtain ⟨t, ht⟩ := hs ⟨x, hx⟩
  exact ⟨t, congrArg Subtype.val ht⟩


/-- A spanning list over a specified proper subfield. -/
theorem spanning (p : ℕ) [Fact p.Prime] (hd : 0 < d) (hr : 0 < r) :
    ∃ c : Fin r → Sky p, (∀ i, c i ∈ cell p (d * r)) ∧
      ∀ x ∈ cell p (d * r), ∃ t : Fin r → cell p d, ∑ i, c i * (t i : Sky p) = x := by
  obtain ⟨fd, cd⟩ := cell_size p hd
  obtain ⟨fb, cb⟩ := cell_size p (Nat.mul_pos hd hr)
  let inc := Subfield.inclusion (cell_grow (p := p) (dvd_mul_right d r))
  let : Algebra (cell p d) (cell p (d * r)) := inc.toAlgebra
  have he : Module.finrank (cell p d) (cell p (d * r)) = r := by
    have hh := Module.natCard_eq_pow_finrank (K := cell p d) (V := cell p (d * r))
    rw [cb, cd, pow_mul] at hh
    exact (Nat.pow_right_injective (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
      (show 1 ≤ d from hd) |>.trans' (by simpa using (Fact.out : p.Prime).two_le))) hh.symm
  let B := Module.finBasisOfFinrankEq (cell p d) (cell p (d * r)) he
  refine ⟨fun i => (B i : Sky p), fun i => (B i).property, fun x hx => ?_⟩
  let y : cell p (d * r) := ⟨x, hx⟩
  refine ⟨fun i => B.repr y i, ?_⟩
  have hh := congrArg (cell p (d * r)).subtype (B.sum_repr y)
  rw [map_sum] at hh
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hh
  rw [mul_comm]
  rfl

end Erdos749.Orchard
