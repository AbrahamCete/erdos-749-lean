import Erdos749.MaskProduct

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Janson

/-!
A one-event cost. Only intersecting pairs (including a harmless
diagonal) will occur in the final bound.
-/

variable {X I : Type} {q : ℕ} [NeZero q] {a : ℝ} (A : I → Finset X)

lemma local_charge (ha : 0 ≤ a) (hb : a ≤ 1) (S : Finset X) (s t : Finset I)
    (w : Mask X q) :
    hit S w * vacant A a s w -
      (∑ j ∈ t, a * (hit (S ∪ A j) w * vacant A a s w)) ≤
      hit S w * (vacant A a s w * vacant A a t w) := by
  have hn := mul_nonneg (hit_nn S w) (vacant_nn A hb s w)
  have he : (∑ j ∈ t, a * (hit (S ∪ A j) w * vacant A a s w)) =
      hit S w * vacant A a s w * (∑ j ∈ t, a * hit (A j) w) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun j _ => by rw [hit_union]; ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (vacant_loss A ha hb t w) hn]

variable [Fintype X]

lemma mean_charge (ha : 0 ≤ a) (hb : a ≤ 1) (S : Finset X) (s t : Finset I)
    (hd : ∀ i ∈ s, Disjoint S (A i)) :
    (rate q S - a * (∑ j ∈ t, rate q (S ∪ A j))) *
      univ.expect (vacant A a s : Mask X q → ℝ) ≤
    univ.expect (fun w : Mask X q => hit S w * (vacant A a s w * vacant A a t w)) := by
  refine le_trans ?_ (expect_le_expect (s := univ) (fun w _ => local_charge A ha hb S s t w))
  rw [expect_sub_distrib,vacancy_free A hd,expect_sum_comm,sub_mul,mul_assoc,sum_mul]
  apply sub_le_sub_left
  rw [Finset.mul_sum]
  exact sum_le_sum fun j _ => by
    rw [← mul_expect]
    exact mul_le_mul_of_nonneg_left (vacancy_cost A ha hb s _) ha

variable [Fintype I]

def influence (q : ℕ) (S : Finset X) :=
  ∑ j : I with ¬ Disjoint S (A j), rate q (S ∪ A j)

omit [Fintype X] in
lemma influence_nn (q : ℕ) (S : Finset X) : 0 ≤ influence A q S :=
  sum_nonneg fun _ _ => rate_nn _ _

lemma charged (ha : 0 ≤ a) (hb : a ≤ 1) (S : Finset X) (s : Finset I) :
    (rate q S - a * influence A q S) * univ.expect (vacant A a s : Mask X q → ℝ) ≤
      univ.expect (fun w : Mask X q => hit S w * vacant A a s w) := by
  by_cases hp : 0 ≤ rate q S - a * influence A q S
  case neg =>
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (not_le.mp hp).le
      (expect_nonneg fun _ _ => vacant_nn A hb _ _))
        (expect_nonneg fun _ _ => mul_nonneg (hit_nn _ _) (vacant_nn A hb _ _))
  let t := s.filter (fun j => ¬ Disjoint S (A j))
  let u := s.filter (fun j => Disjoint S (A j))
  have hi : ∑ j ∈ t, rate q (S ∪ A j) ≤ influence A q S :=
    sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ s))
      (fun _ _ _ => rate_nn _ _)
  have hl (w : Mask X q) : vacant A a s w ≤ vacant A a u w := by
    rw [vacant_partition A a s S w]
    exact mul_le_of_le_one_right (vacant_nn A hb _ _) (vacant_le A ha hb _ _)
  have hx : ∀ i ∈ u, Disjoint S (A i) := fun _ h => (mem_filter.mp h).2
  refine le_trans (mul_le_mul (sub_le_sub_left (mul_le_mul_of_nonneg_left hi ha) _)
    (expect_le_expect fun w _ => hl w) (expect_nonneg fun _ _ => vacant_nn A hb _ _)
    (hp.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hi ha) _))) ?_
  simpa only [u,t,← vacant_partition] using mean_charge (q := q) A ha hb S u t hx

end Erdos749.Janson
