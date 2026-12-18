import Erdos749.ProjectionBoot

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Projection

variable {F G : Finset ℕ} {p q a b k s D T : ℕ}

/-!
Upper natural density vanishes even under the count-only comparison.
A set closed under deletion of high digits in any one base is a special
case, with counting function smaller than every fixed positive power.
-/

variable {A : Set ℕ} {u : ℕ}

lemma cardinal_le (A : Set ℕ) {N q : ℕ} (h : N ≤ q) :
    (box A N).card ≤ (classes A q).card := by
  apply card_le_card
  intro x hx
  obtain ⟨hl,ha⟩ := mem_box.mp hx
  exact mem_filter.mpr ⟨mem_range.mpr (hl.trans_le h),x,ha,Nat.mod_eq_of_lt (hl.trans_le h)⟩

lemma between_moduli (hp : 1 < p) (hb : 0 < b) (hm : Small A p a b D)
    (hu : 0 < u) (ht : a*u ≤ b) (n : ℕ) :
    (box A n).card ^ u ≤ (D^u*p^b)*n := by
  by_cases hn : n = 0
  · simp [hn,box,zero_pow hu.ne']
  obtain ⟨j,h₁,h₂⟩ := exists_nat_pow_near (Nat.one_le_iff_ne_zero.mpr hn)
    (Nat.one_lt_pow hb.ne' hp)
  rw [← pow_mul] at h₂
  have he := (cardinal_le A h₂.le).trans (hm (j+1))
  apply (Nat.pow_le_pow_left he u).trans
  rw [mul_pow,← pow_mul,mul_assoc (D^u)]
  have he' : a*(j+1)*u ≤ b*(j+1) := by
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ ht
  apply Nat.mul_le_mul_left
  apply (Nat.pow_le_pow_right (by omega : 0 < p) he').trans
  rw [pow_mul,pow_succ']
  exact Nat.mul_le_mul_left _ h₁

lemma actual_cap (h : ((Nat.cast (R := ℝ) ∘ sumRep A) ≪ (fun _ => (1:ℝ)))) :
    ∃ (C : ℝ) (k : ℕ), GlobalCap A C ∧ C < 2^(k+1) := by
  obtain ⟨C,hC⟩ := cap_of_bigO h
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 2)
  exact ⟨C,k,hC,hk.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))⟩

theorem comparable_subpower (hp : 1 < p) (hD : 0 < D)
    (h : ((Nat.cast (R := ℝ) ∘ sumRep A) ≪ (fun _ => (1:ℝ))))
    (hm : Comparable A p D) (hu : 0 < u) :
    ∃ K : ℕ, ∀ n : ℕ, (box A n).card ^ u ≤ K*n := by
  obtain ⟨C,k,hc,hC⟩ := actual_cap h
  obtain ⟨a,b,E,hb,_,hsmall,ht⟩ := any_power (by omega) hD hc hC hm hu
  exact ⟨_,between_moduli hp hb hsmall hu ht⟩

theorem comparable_zero (hp : 1 < p) (hD : 0 < D)
    (h : ((Nat.cast (R := ℝ) ∘ sumRep A) ≪ (fun _ => (1:ℝ))))
    (hm : Comparable A p D) :
    Tendsto (fun N => (A+A).partialDensity Set.univ N) atTop (nhds 0) := by
  obtain ⟨C,k,hc,hC⟩ := actual_cap h
  obtain ⟨a,b,E,hb,he,hsmall,ht⟩ := any_power (by omega) hD hc hC hm
    (by decide : 0 < 3)
  refine density_zero hp he hc hC hsmall ?_
  have h₁ : 2*a < b := by omega
  have h₂ : saving a b k ≤ (a+b)^k := Nat.sub_le _ _
  rw [cost,extent,← mul_assoc]
  exact (Nat.mul_le_mul_left _ h₂).trans_lt
    (Nat.mul_lt_mul_of_pos_right h₁ (by positivity))

def ClosedUnderCuts (A : Set ℕ) (p : ℕ) := ∀ x ∈ A, ∀ j : ℕ, x % p^j ∈ A

lemma closed_comparable (hm : ClosedUnderCuts A p) : Comparable A p 1 := by
  intro j
  rw [one_mul]
  refine card_le_card fun z hz => ?_
  obtain ⟨hl,x,hx,rfl⟩ := mem_filter.mp hz
  exact mem_box.mpr ⟨mem_range.mp hl,hm x hx j⟩

theorem truncation_subpower (hp : 1 < p)
    (h : ((Nat.cast (R := ℝ) ∘ sumRep A) ≪ (fun _ => (1:ℝ))))
    (hm : ClosedUnderCuts A p) (hu : 0 < u) :
    ∃ K : ℕ, ∀ n : ℕ, (box A n).card ^ u ≤ K*n :=
  comparable_subpower hp (by decide : 0 < 1) h (closed_comparable hm) hu

theorem truncation_zero (hp : 1 < p)
    (h : ((Nat.cast (R := ℝ) ∘ sumRep A) ≪ (fun _ => (1:ℝ))))
    (hm : ClosedUnderCuts A p) : (A+A).upperDensity = 0 :=
  (comparable_zero hp (by decide : 0 < 1) h (closed_comparable hm)).limsup_eq

end Erdos749.Projection
