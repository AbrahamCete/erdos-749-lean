import Erdos749.OrchardRefine

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {p n b d r : ℕ} [Fact p.Prime]

open Polynomial

/-- Independence of all relative conjugates, over the whole algebraic closure. -/
theorem moore (hd : 0 < d) (he : d * r = n) (hn : 0 < n)
    (w : Fin r → Sky p) (h : ∀ t : Tape p,
      ∑ i, w i * orbit p (d * i.val) (read n t) = 0) : w = 0 := by
  let e (i : Fin r) := p ^ (d * i.val)
  have he' : Function.Injective e := by
    intro i j hij
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hd
      (Nat.pow_right_injective (Fact.out : p.Prime).two_le hij))
  let P : Polynomial (Sky p) := ∑ i, C (w i) * X ^ e i
  obtain ⟨fi, hc⟩ := cell_size p hn
  let := Fintype.ofFinite (cell p n)
  have hz : P = 0 := by
    apply P.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      (f := (Subtype.val : (cell p n) → Sky p)) Subtype.val_injective
    · intro x
      obtain ⟨t, -, ht⟩ := read_onto hn x.property
      rw [← ht]
      simpa only [P, e, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, orbit,
        iterateFrobenius_def] using h t
    · rw [← Nat.card_eq_fintype_card, hc]
      refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := p ^ n - 1) ?_) ?_
      swap
      · exact Nat.sub_lt (pow_pos (Fact.out : p.Prime).pos _) (by decide)
      intro i _
      apply (natDegree_C_mul_le _ _).trans
      rw [natDegree_X_pow]
      have h' : e i < p ^ n := by
        rw [← he]
        exact Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt
          (Nat.mul_lt_mul_of_pos_left i.isLt hd)
      omega
  ext j
  have hh := congrArg (fun Q => coeff Q (e j)) hz
  simpa only [P, finsetSum_coeff, coeff_C_mul_X_pow, he'.eq_iff, coeff_zero,
    sum_ite_eq, mem_univ, ite_true, Pi.zero_apply] using hh

/-- The two coordinate systems give the same ambient linear space. -/
theorem exchange (hd : Dyad d) (he : d * r = n) (hn : 0 < n)
    {T : Type} (x : T → Tape p) (V : Submodule (Sky p) (T → Sky p)) :
    (∀ i : Fin r, (fun t => unit d i.val (x t)) ∈ V) ↔
      (∀ j : Fin r, (fun t => orbit p (d * j.val) (read n (x t))) ∈ V) := by
  obtain ⟨c, hc⟩ := dyadic_coordinates p hd he hn
  let a (j i : Fin r) := orbit p (d * j.val) (c i)
  have eq (j : Fin r) (y : Tape p) : orbit p (d * j.val) (read n y) =
      ∑ i, a j i * unit d i.val y := by
    rw [hc, map_sum]
    refine sum_congr rfl fun i _ => ?_
    have h := in_cell.mp (cell_grow (dvd_mul_right d j.val) (unit_mem d i.val y))
    rw [map_mul]
    exact congrArg (a j i * ·) h
  have eq' (w : Fin r → Sky p) (y : Tape p) :
      ∑ j, w j * orbit p (d * j.val) (read n y) =
      ∑ i, (Fintype.linearCombination (Sky p) a w) i * unit d i.val y := by
    simp_rw [eq, Finset.mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp [Fintype.linearCombination_apply, Finset.sum_apply, Finset.sum_mul]
  constructor
  · intro h j
    have hh : (fun t => orbit p (d * j.val) (read n (x t))) =
        ∑ i : Fin r, a j i • (fun t => unit d i.val (x t)) := by
      ext t
      simp only [eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hh]
    exact V.sum_mem fun i _ => V.smul_mem _ (h i)
  · intro h i
    have hs : Function.Surjective ⇑(Fintype.linearCombination (Sky p) a) := by
      apply LinearMap.surjective_of_injective
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro w hw
      apply moore hd.pos he hn w
      intro t
      rw [eq', hw]
      simp
    obtain ⟨w, hw⟩ := hs (Pi.single i 1)
    have hh : (fun t => unit d i.val (x t)) =
        ∑ j : Fin r, w j • (fun t => orbit p (d * j.val) (read n (x t))) := by
      ext t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eq', hw]
      simp [Pi.single_apply]
    rw [hh]
    exact V.sum_mem fun j _ => V.smul_mem _ (h j)

end Erdos749.Orchard
