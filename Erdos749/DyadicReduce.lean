import Erdos749.DyadicFiber

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Dyadic
open Erdos749.Cube

variable {I : Type} [Fintype I] {P : I → Finset ℕ}

/-!
Normalize any collision: divide out the least dyadic exponent and
all prime columns common to its four terms. The remaining support
pays for all possible normalized exponents.
-/

variable {x : Choice P} {e : Four} {f : I → Pattern} {w : I → ℕ}

lemma cancel_clash {a b : Four} {v : ℕ} (hp : 0 < v) (he : ∀ i, b i*v = a i)
    (h : clash a) : clash b := by
  refine ⟨Nat.eq_of_mul_eq_mul_right hp ?_,?_,?_⟩
  · rw [add_mul,add_mul,he,he,he,he]
    exact h.1
  · intro hh
    exact h.2.1 (by rw [← he,← he 2,hh])
  · intro hh
    exact h.2.2 (by rw [← he,← he 3,hh])

lemma normalize (hp : Pools P) (h : BadAt e x f) :
    ∃ b : Four, (∃ i, b i = 0) ∧ BadAt b x (reduced f) := by
  obtain ⟨j,_,hj⟩ := univ.exists_min_image e univ_nonempty
  let b : Four := fun i => e i - e j
  refine ⟨b,⟨j,Nat.sub_self _⟩,?_⟩
  apply cancel_clash (Nat.mul_pos (show 0 < 2^(e j) by positivity)
    (mult_pos hp x (block f univ))) _ h
  intro i
  rw [scaled,scaled,mul_mul_mul_comm,reduced_row,← pow_add]
  rw [show b i + e j = e i from Nat.sub_add_cancel (hj i (mem_univ i))]

lemma loss_big (hw : ∀ i, 4096 ≤ w i) (h : BadAt e x f) : 4096 ≤ loss w f := by
  obtain ⟨i,hi⟩ := active_at h
  have he : w i = Cube.penalty w f i := by simp [Cube.penalty,hi]
  exact ((hw i).trans_eq he).trans (single_le_prod
    (fun j _ => penalty_pos (fun i => (show 1 < 4096 by decide).trans_le (hw i)) f j)
    (mem_univ i))

lemma height_bound {d : ℕ} (hw : ∀ i, 4096 ≤ w i)
    (hu : ∀ i, ∀ u ∈ P i, u ≤ w i ^ d) (x : Choice P) (f : I → Pattern) (j : Fin 4) :
    entry x f j ≤ 2^(d * loss w f) := by
  have hp (i) := penalty_pos (fun i => (show 1 < 4096 by decide).trans_le (hw i)) f i
  have he : mult x (row f j) ≤ (∏ i ∈ row f j, Cube.penalty w f i)^d := by
    rw [← prod_pow]
    apply Finset.prod_le_prod
    intro i hi
    have hh : f i ≠ ∅ := nonempty_iff_ne_empty.mp ⟨j,(mem_filter.mp hi).2⟩
    rw [Cube.penalty,ite_eq_right hh]
    exact hu i _ (x i).property
  have hl : (∏ i ∈ row f j, Cube.penalty w f i) ≤ loss w f :=
    prod_le_prod_of_subset_of_one_le (subset_univ _) (fun i _ _ => hp i)
  rw [mul_comm d,pow_mul]
  exact he.trans (Nat.pow_le_pow_left (hl.trans Nat.lt_two_pow_self.le) d)

lemma bounded_profile (hp : Pools P) (hw : ∀ i, 4096 ≤ w i)
    (hu : ∀ i, ∀ u ∈ P i, u ≤ w i^512) (h : BadAt e x f) (hz : ∃ i, e i = 0)
    (j : Fin 4) : e j < (loss w f)^2 := by
  have hh := loss_big hw h
  refine (bounded_span (fun i => mult_pos hp x (row f i)) (height_bound hw hu x f) h hz j).trans_lt ?_
  nlinarith

end Erdos749.Dyadic
