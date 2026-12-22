import Erdos749.DeltaDegree

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Delta
open Orchard
open Trellis (mixed Bound meet mem_meet)
open Page (Covers)

variable {p n m q k d r i j N M : ℕ} [Fact p.Prime]

/-! A choice of basis coordinates. Only two univariate root lists
must be excluded; both are tested away from the zero polynomial at 1. -/

open Polynomial
variable {a b c x y z : Sky p}

def rayBad (p n : ℕ) [Fact p.Prime] (i : Bool) : (Sky p)[X] :=
  test p i (axis X (X^(p^n)))

lemma basic (hp : 5 ≤ p) : (-3 : Sky p) ≠ 0 := by
  apply neg_ne_zero.mpr
  simpa using (show (↑(3:ℕ) : Sky p) ≠ 0 from fun he =>
    Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega : 3 < p)
      ((CharP.cast_eq_zero_iff (Sky p) p 3).mp he))

lemma fixed_three (p : ℕ) [Fact p.Prime] : (-3 : Sky p)^p = -3 := by
  simpa only [orbit,iterateFrobenius_def,pow_one] using
    (show orbit p 1 (-3) = -3 by rw [map_neg,map_ofNat])

lemma safe_one (hp : 5 ≤ p) (i : Bool) :
    test p i (axis (1 : Sky p) 1) ≠ 0 := by
  have hh : (-2 : Sky p)^p = -2 := by
    simpa only [orbit,iterateFrobenius_def,pow_one] using
      (show orbit p 1 (-2) = -2 by rw [map_neg,map_ofNat])
  have he : bend p (axis (1 : Sky p) 1) = -3 := by
    simp only [bend,axis,one_pow,mul_one,one_add_one_eq_two,pow_succ,hh]
    ring
  cases i
  · simpa only [test,Bool.false_eq_true,ite_false,he] using basic hp
  have h₃ : (-3 : Sky p)^(p-1) = 1 := by
    apply mul_right_cancel₀ (basic hp)
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p),one_mul,fixed_three]
  simp only [test,ite_true,he,h₃]
  simp only [axis]
  convert basic hp using 1
  ring

lemma rayBad_eval (i : Bool) (x : Sky p) :
    (rayBad p n i).eval x = test p i (axis x (orbit p n x)) := by
  unfold rayBad
  change evalRingHom x _ = _
  rw [map_test,map_axis]
  simp [orbit,iterateFrobenius_def]

lemma rayBad_ne (hp : 5 ≤ p) (i : Bool) : rayBad p n i ≠ 0 := by
  intro he
  have hh := rayBad_eval (n:=n) i (1 : Sky p)
  rw [he,eval_zero,map_one] at hh
  exact safe_one hp i hh.symm

lemma rayBad_size (hp : 5 ≤ p) (i : Bool) :
    (rayBad p n i).roots.toFinset.card ≤ p^2*(1+p^n) := by
  have h : Limit (1+p^n) (axis X (X^(p^n)) : V (Sky p)[X]) := by
    have hu : Low 1 (X : (Sky p)[X]) := by simp [Low]
    have hv : Low (p^n) (X^(p^n) : (Sky p)[X]) := by simp [Low]
    refine ⟨hu.mul hv,?_,by simp [Low,axis]⟩
    simp only [Low,axis,natDegree_neg]
    exact (hu.up (Nat.le_add_right ..)).add (hv.up (Nat.le_add_left ..))
  exact (h.test_le (by omega : 2 ≤ p) i).roots

structure Frame (p n : ℕ) [Fact p.Prime] where
  hp : 5 ≤ p
  a : Sky p
  hea : a ∈ cell p (3*n)
  fresh : orbit p n a ≠ a
  safe : ∀ i, test p i (axis a (orbit p n a)) ≠ 0

def pond (p : ℕ) [Fact p.Prime] (hn : 0 < n) :=
  (Set.finite_coe_iff.mp (cell_size p hn).1).toFinset

@[simp] lemma mem_pond {hn : 0 < n} : x ∈ pond p hn ↔ x ∈ cell p n :=
  Set.Finite.mem_toFinset _

lemma pond_size (p : ℕ) [Fact p.Prime] (hn : 0 < n) : (pond p hn).card = p^n := by
  obtain ⟨hf,hq⟩ := cell_size p hn
  let := Fintype.ofFinite (cell p n)
  rw [pond,Set.Finite.card_toFinset,← Nat.card_eq_fintype_card]
  exact hq

lemma frame (hp : 5 ≤ p) (hn : 0 < n) (hl : 5*p^2 ≤ p^n) : Nonempty (Frame p n) := by
  let U := pond p hn
  let V := pond p (by omega : 0 < 3*n)
  have hu : U.card = p^n := pond_size p hn
  have hv : V.card = p^(3*n) := pond_size p _
  let L := (rayBad p n true).roots.toFinset ∪ (rayBad p n false).roots.toFinset
  have h : (U ∪ L).card < V.card := by
    apply lt_of_le_of_lt (card_union_le ..)
    apply lt_of_le_of_lt (Nat.add_le_add_left (card_union_le ..) _)
    apply lt_of_le_of_lt (Nat.add_le_add_left (Nat.add_le_add
      (rayBad_size hp true) (rayBad_size hp false)) _)
    rw [hu,hv,mul_comm 3,pow_mul]
    have hq₀ : 5 ≤ p^n := by nlinarith
    nlinarith [Nat.mul_le_mul_right (p^n) hl, Nat.mul_le_mul_right ((p^n)^2) hq₀]
  obtain ⟨x,hx,he⟩ := exists_mem_notMem_of_card_lt_card h
  obtain ⟨ha,hb⟩ := not_or.mp (fun h => he (mem_union.mpr h))
  refine ⟨hp,x,mem_pond.mp hx,
    fun h => ha (mem_pond.mpr (in_cell.mpr h)),?_⟩
  intro i hi
  rw [← rayBad_eval] at hi
  have hc := Multiset.mem_toFinset.mpr ((mem_roots (rayBad_ne hp i)).mpr hi)
  exact hb (by cases i; exact mem_union_right _ hc; exact mem_union_left _ hc)

end Erdos749.Delta
