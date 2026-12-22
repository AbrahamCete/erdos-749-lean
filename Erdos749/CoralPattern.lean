import Erdos749.CoralAction

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

variable {a b d h i j k l m n p r s t u v w D M N : ℕ}

open Polynomial

/-- A factorization of the circumference, with even-dimensional factors. -/
structure Pattern (d n : ℕ) where
  pos : 0 < d
  width : Fin n → ℕ
  part : Fin n → ℤ[X]
  law : ∀ i, (part i).Monic
  span : ∀ i, (part i).natDegree = 2 * width i
  all : ∏ i, part i = X^d-1

namespace Pattern
variable (p : Pattern d n)

abbrev Row := Bool × Σ i, Fin (p.width i)

def back (u : ℕ) := ∏ i : Fin n with u ≤ i.val, p.part i

def depth (u : ℕ) := ∑ i : Fin n with u ≤ i.val, p.width i

theorem monic (u : ℕ) : (p.back u).Monic :=
  monic_prod_of_monic _ _ fun i _ => p.law i

theorem height (u : ℕ) : (p.back u).natDegree = 2 * p.depth u := by
  unfold back depth
  rw [natDegree_prod _ _ (fun i _ => (p.law i).ne_zero),Finset.mul_sum]
  exact sum_congr rfl fun i _ => p.span i

lemma back_zero : p.back 0 = X ^ d - 1 := by simp [back,p.all]

lemma back_end : p.back n = 1 := by
  unfold back
  exact prod_eq_one fun i hi => (not_le_of_gt i.isLt (mem_filter.mp hi).2).elim

lemma back_next (i : Fin n) : p.back i = p.back (i.val+1) * p.part i := by
  have he : ({j : Fin n | i.val ≤ j.val} : Finset (Fin n)) =
      insert i ({j : Fin n | i.val+1 ≤ j.val} : Finset (Fin n)) := by
    ext j
    simp only [mem_insert,mem_filter,mem_univ,true_and,Fin.ext_iff]
    omega
  unfold back
  rw [he,prod_insert (by simp),mul_comm]

lemma room : d = 2 * ∑ i, p.width i := by
  have he := p.height 0
  have hh : ((X:ℤ[X]) ^ d - 1).natDegree = d := by
    simpa using (natDegree_X_pow_sub_C (n := d) (r := (1:ℤ)))
  rw [back_zero,hh] at he
  simpa [depth] using he

lemma rows : Fintype.card p.Row = d := by
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_sigma]
  simpa using p.room.symm

def price (i : Fin n) (b : Bool) (a : p.Row) :=
  if a.1 = b ∧ a.2.1 = i then 2 else 0

lemma price_sum (i : Fin n) (b : Bool) : ∑ a, p.price i b a = 2 * p.width i := by
  cases b <;> simp [price,Fintype.sum_prod_type,Fintype.sum_sigma,mul_comm]

def charge (l : Bool → ℕ) (a : p.Row) := if l a.1 ≤ a.2.1.val then 1 else 0

lemma charge_sum (l : Bool → ℕ) :
    ∑ a, p.charge l a = p.depth (l true) + p.depth (l false) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_sigma, Fintype.sum_sigma]
  simp [charge,depth,sum_filter,apply_ite Finset.card]

def rounds (d : ℕ) := 10*d+10+2*d*d

def limit (d : ℕ) := 2 * rounds d

end Pattern

end Erdos749.Coral
