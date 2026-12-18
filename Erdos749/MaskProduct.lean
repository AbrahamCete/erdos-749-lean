import Erdos749.Mask

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Janson

/-!
Soft avoidance products indexed by the constraints. For a fixed exceptional
event the factors outside its neighborhood are entirely unchanged by forcing.
-/

variable {X I : Type} {q : ℕ} [NeZero q] {a : ℝ} (A : I → Finset X)

def part (a : ℝ) (i : I) (w : Mask X q) := 1 - a * hit (A i) w

def vacant (a : ℝ) (s : Finset I) (w : Mask X q) := ∏ i ∈ s, part A a i w

lemma part_nn (ha : a ≤ 1) (i : I) (w : Mask X q) : 0 ≤ part A a i w := by
  rcases hit_or (A i) w with h|h <;> simp [part,h,ha]

lemma part_le (ha : 0 ≤ a) (i : I) (w : Mask X q) : part A a i w ≤ 1 :=
  sub_le_self _ (mul_nonneg ha (hit_nn _ _))

lemma vacant_nn (ha : a ≤ 1) (s : Finset I) (w : Mask X q) : 0 ≤ vacant A a s w :=
  prod_nonneg (fun _ _ => part_nn A ha _ _)

lemma vacant_le (ha : 0 ≤ a) (hb : a ≤ 1) (s : Finset I) (w : Mask X q) :
    vacant A a s w ≤ 1 :=
  prod_le_one₀ (fun _ _ => part_nn A hb _ _) (fun _ _ => part_le A ha _ _)

lemma vacant_force (ha : 0 ≤ a) (hb : a ≤ 1) (s : Finset I) (S : Finset X) (w : Mask X q) :
    vacant A a s (force S w) ≤ vacant A a s w :=
  prod_le_prod₀ (fun _ _ => part_nn A hb _ _)
    (fun _ _ => sub_le_sub_left (mul_le_mul_of_nonneg_left (hit_force S _ w) ha) _)

lemma vacant_force_eq {s : Finset I} {S : Finset X}
    (h : ∀ i ∈ s, Disjoint S (A i)) (w : Mask X q) :
    vacant A a s (force S w) = vacant A a s w :=
  prod_congr rfl fun i hi => by rw [part,part,hit_force_disjoint (h i hi)]

lemma vacant_loss (ha : 0 ≤ a) (hb : a ≤ 1) (s : Finset I) (w : Mask X q) :
    1 - vacant A a s w ≤ ∑ j ∈ s, a * hit (A j) w := by
  induction s using Finset.induction_on with
  | empty => simp [vacant]
  | @insert j s hj ih =>
    rw [show vacant A a (insert j s) w = (1 - a * hit (A j) w) * vacant A a s w from
      prod_insert hj, sum_insert hj]
    linarith only [ih,mul_le_mul_of_nonneg_left (vacant_le A ha hb s w)
      (mul_nonneg ha (hit_nn (A j) w))]

lemma vacant_partition (a : ℝ) (s : Finset I) (S : Finset X) (w : Mask X q) :
    vacant A a s w = vacant A a (s.filter fun j => Disjoint S (A j)) w *
      vacant A a (s.filter fun j => ¬ Disjoint S (A j)) w := by
  rw [vacant,vacant,vacant,prod_filter_mul_prod_filter_not]

def rate (q : ℕ) (S : Finset X) : ℝ := (q:ℝ)⁻¹ ^ S.card

lemma rate_nn (q : ℕ) (S : Finset X) : 0 ≤ rate q S := by
  unfold rate
  positivity

variable [Fintype X]

lemma vacancy_cost (ha : 0 ≤ a) (hb : a ≤ 1) (s : Finset I) (S : Finset X) :
    (univ.expect fun w : Mask X q => hit S w * vacant A a s w) ≤
      rate q S * univ.expect (vacant A a s : Mask X q → ℝ) := by
  rw [force_identity]
  exact mul_le_mul_of_nonneg_left (expect_le_expect (fun w _ => vacant_force A ha hb s S w))
    (rate_nn _ _)

lemma vacancy_free {s : Finset I} {S : Finset X}
    (h : ∀ i ∈ s, Disjoint S (A i)) :
    (univ.expect fun w : Mask X q => hit S w * vacant A a s w) =
      rate q S * univ.expect (vacant A a s : Mask X q → ℝ) := by
  rw [force_identity]
  simp only [vacant_force_eq A h,rate]

end Erdos749.Janson
