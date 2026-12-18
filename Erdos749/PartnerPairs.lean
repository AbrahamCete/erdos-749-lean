import Erdos749.FourthMatch

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Partner

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {g p l t z y x L K : ℕ} {I : Finset ℕ} {P : Finset Pair}

/-!
A short pair is ordered and has nonzero gap strictly below the
specified width. The bound is global: the endpoints have no cutoff.
Using arbitrary finite subsets also rules out infinitely many
repetitions of a single gap, without taking any infinite sums.
-/

def near (D : Set ℕ) (N : ℕ) (v : Pair) : Prop :=
  v.1 ∈ D ∧ v.2 ∈ D ∧ v.1 ≠ v.2 ∧ v.1 < v.2+N ∧ v.2 < v.1+N

def economy (D : Set ℕ) (p d : ℕ) :=
  ∀ (N : ℕ) (P : Finset Pair), (∀ v ∈ P, near D N v) → P.card ≤ d*N^(p+1)

def gap (v : Pair) := v.1-v.2+(v.2-v.1)

theorem low (hd : ∀ n, sumRep D n ≤ 3) : economy D 0 4 := by
  intro N P hp
  have hh : Set.MapsTo gap P (range N) := by
    intro v hv
    obtain ⟨_,_,_,ha,hb⟩ := hp _ hv
    exact mem_range.mpr (by unfold gap; omega)
  have he (j : ℕ) : (P.filter (fun v => gap v = j)).card ≤ 4 := by
    let V := centers D 0 j ×ˢ (univ : Finset Bool)
    have hs : V.card ≤ 4 := by
      rw [show V = centers D 0 j ×ˢ (univ : Finset Bool) from rfl,card_product]
      simpa using Nat.mul_le_mul_right 2 (centers_card D 0 j)
    refine le_trans ?_ hs
    refine card_le_card_of_injOn (fun v => (max v.1 v.2,decide (v.1 < v.2))) ?_ ?_
    · intro v hv
      obtain ⟨h,hj⟩ := mem_filter.mp hv
      obtain ⟨ha,hb,hc,_,_⟩ := hp v h
      unfold gap at hj
      refine mem_product.mpr ⟨centers_mem hd ?_,mem_univ _⟩
      change bridge D 0 j (max v.1 v.2)
      rcases lt_or_gt_of_ne hc with h|h
      · rw [max_eq_right h.le]
        exact ⟨by omega,⟨by omega,by simpa using hb⟩,by omega,by rwa [show v.2-j=v.1 by omega]⟩
      · rw [max_eq_left h.le]
        exact ⟨by omega,⟨by omega,by simpa using ha⟩,by omega,by rwa [show v.1-j=v.2 by omega]⟩
    · intro v hv w hw he
      have h := (mem_filter.mp hv).2
      have h' := (mem_filter.mp hw).2
      unfold gap at h h'
      simp only [Prod.mk.injEq,decide_eq_decide] at he
      exact Prod.ext (by omega) (by omega)
  rw [card_eq_sum_card_fiberwise hh]
  exact (sum_le_sum (s := range N) fun j _ => he j).trans_eq (by simp [mul_comm])

end Erdos749.Trap.Partner
