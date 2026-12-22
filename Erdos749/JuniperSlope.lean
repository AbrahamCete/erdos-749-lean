import Erdos749.CedarRate
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.NumberTheory.Chebyshev

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Juniper
open Cedar

variable {a b c d e f g h i j k l m n p q r s t u v w x y z R H L N M : ℕ}

/-! Projection in a prime plane. Keep both signs at one slope:
the two additive energies agree, not just their averages. -/

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def ray (r : F) (z : F × F) := z.1 + r*z.2

def shade (A : Finset F) (r : F) := (A ×ˢ A).image (ray r)

def strikes {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) :=
  ∑ x ∈ S, ∑ y ∈ S, if f y = f x then (1:ℕ) else 0

lemma loss {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) :
    S.card ^ 2 ≤ (S.image f).card * strikes S f := by
  let c (b : β) := (S.filter fun a => f a = b).card
  have he : strikes S f = ∑ b ∈ S.image f, (c b)^2 := by
    have hu := sum_fiberwise_of_maps_to (s:=S) (t:=S.image f) (g:=f)
      (fun a ha => mem_image_of_mem f ha) (fun a => c (f a))
    have hh (b : β) : (∑ a ∈ S with f a = b, c (f a)) = c b ^ 2 := by
      refine (sum_congr rfl fun a ha => congrArg c (mem_filter.mp ha).2).trans ?_
      rw [sum_const,smul_eq_mul,pow_two]
    unfold strikes
    simp only [sum_boole,Nat.cast_id]
    exact hu.symm.trans (sum_congr rfl (fun b _ => hh b))
  rw [he]
  have hc : S.card = ∑ b ∈ S.image f, c b := card_eq_sum_card_image f _
  conv_lhs => rw [hc]
  simpa only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] using
    sum_mul_sq_le_sq_mul_sq (S.image f) (fun _ => (1:ℕ)) c

lemma swerve (x y : F × F) :
    (∑ r : F, if ray r y = ray r x then (1:ℕ) else 0)
      ≤ (if y=x then Fintype.card F else 0)+1 := by
  by_cases h : y = x
  · subst y; simp
  rw [ite_eq_right h,zero_add,sum_boole,Nat.cast_id]
  apply card_le_one.mpr
  intro r hr s hs
  have hu := (mem_filter.mp hr).2
  have hv := (mem_filter.mp hs).2
  have he : (r-s)*(y.2-x.2) = 0 := by
    unfold ray at hu hv
    linear_combination hu - hv
  rcases mul_eq_zero.mp he with hi|hi
  · exact sub_eq_zero.mp hi
  · have hh := sub_eq_zero.mp hi
    unfold ray at hu
    rw [hh] at hu
    exact False.elim (h (Prod.ext (add_right_cancel hu) hh))

lemma survey (S : Finset (F × F)) :
    ∑ r : F, strikes S (ray r) ≤ S.card * (Fintype.card F+S.card) := by
  unfold strikes
  rw [sum_comm]
  apply le_trans (b:=∑ _x ∈ S, (Fintype.card F+S.card))
  · apply sum_le_sum
    intro x hx
    rw [sum_comm]
    apply (sum_le_sum (fun y _ => swerve x y)).trans
    simp [sum_add_distrib,hx]
  · simp

omit [Fintype F] in
lemma both (A : Finset F) (r : F) :
    strikes (A ×ˢ A) (ray (-r)) = strikes (A ×ˢ A) (ray r) := by
  unfold strikes
  simp only [sum_product,ray,neg_mul]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro d _
  have he : c + -(r*b) = a + -(r*d) ↔ c + r*d = a + r*b := by
    constructor <;> intro hh <;> linear_combination hh
  simp only [he]
  rfl

lemma view (A : Finset F) (ha : A.Nonempty) :
    ∃ r : F, ∀ s ∈ ({r,-r} : Finset F),
      Fintype.card F * A.card^2 ≤ (shade A s).card * (Fintype.card F + A.card^2) := by
  let S := A ×ˢ A
  let q := Fintype.card F
  have hp := Fintype.card_pos (α:=F)
  have he : S.card = A.card^2 := by rw [pow_two]; exact card_product ..
  have hS : 0 < S.card := card_pos.mpr (ha.product ha)
  have hr : ∃ r : F, q * strikes S (ray r) ≤ S.card * (q+S.card) := by
    by_contra! hh
    have hu := sum_lt_sum_of_nonempty univ_nonempty (fun r _ => hh r)
    rw [sum_const,smul_eq_mul,card_univ,← mul_sum] at hu
    exact hu.not_ge (Nat.mul_le_mul_left q (survey S))
  obtain ⟨r,hr⟩ := hr
  refine ⟨r,fun s hs => ?_⟩
  have hw : q * strikes S (ray s) ≤ S.card * (q+S.card) := by
    rcases mem_insert.mp hs with h|h
    · rwa [h]
    · rw [mem_singleton] at h; rwa [h,show strikes S (ray (-r)) = _ from both A r]
  rw [← he]
  apply Nat.le_of_mul_le_mul_left _ hS
  calc
    _ = q * S.card^2 := by ring
    _ ≤ q * ((shade A s).card * strikes S (ray s)) := Nat.mul_le_mul_left q (loss S _)
    _ = (shade A s).card * (q * strikes S (ray s)) := by ring
    _ ≤ (shade A s).card * (S.card * (q+S.card)) := Nat.mul_le_mul_left _ hw
    _ = _ := by unfold q;ring

lemma wide (A : Finset F) (ha : Fintype.card F < A.card^2) :
    ∃ r : F, Fintype.card F < 2*(shade A r).card ∧
             Fintype.card F < 2*(shade A (-r)).card := by
  have hp := Fintype.card_pos (α:=F)
  have hw : A.Nonempty := card_pos.mp (by by_contra! h; rw [show A.card=0 by omega] at ha; simp at ha)
  obtain ⟨r,hr⟩ := view A hw
  have step (s : F) (hs : s ∈ ({r,-r} : Finset F)) :
      Fintype.card F < 2*(shade A s).card := by
    by_contra! hn
    have h₁ := Nat.mul_le_mul_right (Fintype.card F + A.card^2) hn
    have h₂ := Nat.mul_lt_mul_of_pos_left ha hp
    nlinarith only [h₁,h₂,hr s hs]
  exact ⟨r,step _ (by simp),step _ (by simp)⟩

end Erdos749.Juniper
