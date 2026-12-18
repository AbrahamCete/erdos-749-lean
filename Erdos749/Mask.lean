import Erdos749.Kernel

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Janson

/-!
Finite uniform masks. Forcing selected coordinates to zero gives the
one-sided correlation estimate needed in the avoidance bound.
-/

variable {X I : Type} {q : ℕ} [NeZero q]

abbrev Mask (X : Type) (q : ℕ) := X → Fin q

def hit (S : Finset X) (w : Mask X q) : ℝ :=
  if ∀ x ∈ S, w x = 0 then 1 else 0

def force (S : Finset X) (w : Mask X q) : Mask X q :=
  fun x => if x ∈ S then 0 else w x

lemma hit_or (S : Finset X) (w : Mask X q) : hit S w = 0 ∨ hit S w = 1 := by
  unfold hit
  split <;> simp

lemma hit_nn (S : Finset X) (w : Mask X q) : 0 ≤ hit S w :=
  (hit_or S w).elim (fun h => h.ge) (fun h => h.ge.trans' zero_le_one)

lemma hit_union (S T : Finset X) (w : Mask X q) : hit (S ∪ T) w = hit S w * hit T w := by
  have he : (∀ x ∈ S ∪ T, w x = 0) ↔ (∀ x ∈ S, w x = 0) ∧ (∀ x ∈ T, w x = 0) := by
    simp [or_imp, forall_and]
  simp only [hit,he,ite_and]
  split_ifs <;> simp_all

lemma hit_force (S T : Finset X) (w : Mask X q) : hit T w ≤ hit T (force S w) := by
  by_cases h : ∀ x ∈ T, w x = 0
  · have he : ∀ x ∈ T, force S w x = 0 := by
      intro x hx
      simp [force,h x hx]
    unfold hit
    rw [ite_eq_left h, ite_eq_left he]
  · simpa only [hit, ite_eq_right h] using hit_nn T (force S w)

lemma hit_force_disjoint {S T : Finset X} (h : Disjoint S T) (w : Mask X q) :
    hit T (force S w) = hit T w := by
  have he : (∀ x ∈ T, force S w x = 0) ↔ (∀ x ∈ T, w x = 0) := by
    apply forall_congr' fun x => forall_congr' fun hx => ?_
    have hn : x ∉ S := fun hs => disjoint_left.mp h hs hx
    simp [force,hn]
  simp [hit,he]

def exchange (S : Finset X) : Equiv.Perm (Mask X q × Mask X q) :=
  let f : Mask X q × Mask X q → Mask X q × Mask X q := fun p =>
    (fun x => if x ∈ S then p.2 x else p.1 x, fun x => if x ∈ S then p.1 x else p.2 x)
  have he : Function.Involutive f := by
    intro w
    ext x <;> by_cases h : x ∈ S <;> simp [f,h]
  ⟨f,f,he,he⟩

lemma exchange_hit (S : Finset X) (f : Mask X q → ℝ) (w v : Mask X q) :
    hit S (exchange S (w,v)).1 * f (exchange S (w,v)).1 = hit S v * f (force S w) := by
  have he : hit S (exchange S (w,v)).1 = hit S v := by
    have hu : (∀ x ∈ S, (exchange S (w,v)).1 x = 0) ↔ (∀ x ∈ S, v x = 0) := by
      apply forall_congr' fun x => forall_congr' fun hx => ?_
      simp [exchange,hx]
    simp [hit,hu]
  rw [he]
  by_cases h : ∀ x ∈ S, v x = 0
  · have hx : (exchange S (w,v)).1 = force S w := by
      funext x
      by_cases hp : x ∈ S
      · simp [exchange,force,hp,h x hp]
      · simp [exchange,force,hp]
    rw [hx]
  · simp [hit,h]

variable [Fintype X]

lemma mean_hit (S : Finset X) :
    (univ.expect fun w : Mask X q => hit S w) = (q:ℝ)⁻¹ ^ S.card := by
  let f (x : X) (y : Fin q) : ℝ := if x ∈ S then (if y = 0 then 1 else 0) else 1
  have he (w : Mask X q) : hit S w = ∏ x, f x (w x) := by
    unfold f
    rw [← prod_filter, prod_boole]
    simp [hit]
  have hc : (Fintype.card (Mask X q):ℝ) = ∏ _x : X, (q:ℝ) := by
    simp [Mask]
  have hp (x : X) : (∑ j, f x j) / (q:ℝ) = if x ∈ S then (q:ℝ)⁻¹ else 1 := by
    by_cases h : x ∈ S <;> simp [f,h, NeZero.ne q]
  rw [expect_eq_sum_div_card, card_univ, hc]
  simp_rw [he]
  rw [← Fintype.prod_sum f, ← prod_div_distrib]
  simp_rw [hp]
  rw [← prod_filter]
  simp

lemma force_identity (S : Finset X) (f : Mask X q → ℝ) :
    (univ.expect fun w => hit S w * f w) =
      (q:ℝ)⁻¹ ^ S.card * univ.expect (fun w => f (force S w)) := by
  let F (z : Mask X q × Mask X q) := hit S z.1 * f z.1
  have he : univ.expect (fun z => F (exchange S z)) = univ.expect F := by
    rw [expect_eq_sum_div_card,expect_eq_sum_div_card,Equiv.sum_comp (exchange S)]
  rw [← univ_product_univ,expect_product,expect_product] at he
  simp only [F,exchange_hit,← expect_mul,← mul_expect,mean_hit,expect_const univ_nonempty] at he
  exact he.symm

end Erdos749.Janson
