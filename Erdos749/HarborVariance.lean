import Erdos749.HarborStrike

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Harbor
open Trellis

open scoped BigOperators
open Function
variable {G : Type} [AddCommGroup G] {s t : Finset G} {x y z : G} {C k v : ℕ}

variable [Fintype G]
variable {D : Family G k} {p q : Match k} {u : Phase G k}

def Opposite (D : Family G k) (C : ℕ) :=
  ∀ p : Match k, Bound (D (a p)) (D (b p)) C

def total (D : Family G k) (z : G) (u : Phase G k) : ℝ := ∑ p, score D z p u

def mean (G : Type) [Fintype G] (k v : ℕ) : ℝ := (k:ℝ)^2 * mass G v

omit [Fintype G] in
lemma score_bound (h : Opposite D C) :
    0 ≤ score D z p u ∧ score D z p u ≤ C :=
  ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (h p _)⟩

lemma pair_terms (hs : ∀ i, (D i).card = v) (hc : Opposite D C) (z : G)
    (p q : Match k) : (𝔼 u, score D z p u * score D z q u) ≤
    mass G v ^ 2 + if p = q then C * mass G v else 0 := by
  by_cases h : p = q
  · subst q
    have hh : (𝔼 u, score D z p u * score D z p u) ≤
        𝔼 u, C * score D z p u := by
      apply avg_le
      intro u
      exact mul_le_mul_of_nonneg_right (score_bound hc).2 (score_bound hc).1
    rw [← Finset.mul_expect, score_avg D hs] at hh
    rw [ite_eq_left rfl]
    exact hh.trans (le_add_of_nonneg_left (sq_nonneg _))
  · rw [cross D hs z h, ite_eq_right h, add_zero]

lemma total_avg (hs : ∀ i, (D i).card = v) (z : G) :
    (𝔼 u, total D z u) = mean G k v := by
  simp [total, avg_sum, score_avg D hs, Match, mean, sq]

lemma near_square (hs : ∀ i, (D i).card = v) (hc : Opposite D C) (z : G) :
    (𝔼 u, total D z u ^ 2) ≤ mean G k v ^ 2 + C * mean G k v := by
  simp only [total, sq, sum_mul, mul_sum, avg_sum]
  refine le_trans (sum_le_sum (s := univ) (fun p _ => sum_le_sum (s := univ)
    (fun q _ => pair_terms hs hc z q p))) ?_
  simp [sum_add_distrib, mean, Match]
  exact le_of_eq (by ring)

lemma variation (hs : ∀ i, (D i).card = v) (hc : Opposite D C) (z : G) :
    (𝔼 u, (total D z u - mean G k v)^2) ≤ C * mean G k v := by
  simp only [sub_sq, Finset.expect_add_distrib, Finset.expect_sub_distrib,
    ← Finset.expect_mul, ← Finset.mul_expect, Fintype.expect_const, total_avg hs]
  linarith [near_square hs hc z]

lemma mean_eq (G : Type) [Fintype G] (k v : ℕ) :
    mean G k v = ((k:ℝ)*v)^2 / Fintype.card G := by unfold mean mass; ring

lemma misses (hs : ∀ i, (D i).card = v) (hc : Opposite D C) (hm : 0 < mean G k v)
    (z : G) : prob (fun u => total D z u = 0) ≤ C / mean G k v := by
  have hh (u : Phase G k) (hu : total D z u = 0) :
      mean G k v ^ 2 ≤ (total D z u - mean G k v)^2 := by simp [hu]
  refine (prob_markov (fun _ => sq_nonneg _) (by positivity) hh).trans ?_
  refine (div_le_div_of_nonneg_right (variation hs hc z) (sq_nonneg _)).trans_eq ?_
  field_simp

end Erdos749.Harbor
