import Erdos749.MaskCost

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Janson

/-!
A Janson bound proved by deleting one factor at a time. The overlap sum
is ordered and includes its diagonal. No independence of overlapping
events is used; repeated constraints are allowed.
-/

variable {X I : Type} {q : ℕ} [NeZero q] {a : ℝ} (A : I → Finset X)

variable [Fintype I]

def total (q : ℕ) := ∑ i, rate q (A i)
def dependency (q : ℕ) := ∑ i, influence A q (A i)
def fee (q : ℕ) (a : ℝ) (i : I) := -a * rate q (A i) + a^2 * influence A q (A i)

lemma dependency_ge (hA : ∀ i, (A i).Nonempty) (q : ℕ) :
    total A q ≤ dependency A q := by
  refine sum_le_sum fun i _ => ?_
  have hi : ¬Disjoint (A i) (A i) := by simpa using (hA i).ne_empty
  have hh : i ∈ univ.filter (fun j => ¬ Disjoint (A i) (A j)) :=
    mem_filter.mpr ⟨mem_univ _,hi⟩
  have := single_le_sum (f := fun j => rate q (A i ∪ A j))
    (fun _ _ => rate_nn _ _) hh
  rw [union_idempotent] at this
  exact this

lemma fee_sum (q : ℕ) (a : ℝ) :
    ∑ i, fee A q a i = -a * total A q + a^2 * dependency A q := by
  simp only [fee,total,dependency,sum_add_distrib,Finset.mul_sum]

variable [Fintype X]

lemma discount (ha : 0 ≤ a) (hb : a ≤ 1) {s : Finset I} {i : I} (hi : i ∉ s) :
    univ.expect (vacant A a (insert i s) : Mask X q → ℝ) ≤
      exp (fee A q a i) * univ.expect (vacant A a s : Mask X q → ℝ) := by
  have he (w : Mask X q) :
      vacant A a (insert i s) w = vacant A a s w - a * (hit (A i) w * vacant A a s w) := by
    rw [vacant,vacant,prod_insert hi,part]; ring
  simp_rw [he]
  rw [expect_sub_distrib,← mul_expect]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp (fee A q a i))
    (expect_nonneg fun _ _ => vacant_nn A hb _ _))
  unfold fee
  linarith only [mul_le_mul_of_nonneg_left (charged (q := q) A ha hb (A i) s) ha]

lemma vacant_bound (ha : 0 ≤ a) (hb : a ≤ 1) (s : Finset I) :
    univ.expect (vacant A a s : Mask X q → ℝ) ≤ exp (∑ i ∈ s, fee A q a i) := by
  induction s using Finset.induction_on with
  | empty => unfold vacant; simp [expect_const univ_nonempty]
  | @insert i s hi ih =>
    rw [sum_insert hi,exp_add]
    exact (discount A ha hb hi).trans (mul_le_mul_of_nonneg_left ih (exp_pos _).le)

def misses (w : Mask X q) : ℝ := if ∀ i, hit (A i) w = 0 then 1 else 0

omit [Fintype X] in
lemma misses_le (hb : a ≤ 1) (w : Mask X q) : misses A w ≤ vacant A a univ w := by
  unfold misses
  split
  next h => simp [vacant,part,h]
  next => exact vacant_nn A hb _ _

theorem avoidance (hA : ∀ i, (A i).Nonempty) (ht : 0 < total A q)
    {B M : ℝ} (hb : 0 < B) (h : dependency A q * M ≤ B * (total A q)^2) :
    univ.expect (misses A : Mask X q → ℝ) ≤ exp (-(M/(4*B))) := by
  let r := total A q
  let d := dependency A q
  have hr : r ≤ d := dependency_ge A hA q
  have hd : 0 < d := ht.trans_le hr
  let a := r/(2*d)
  have ha : 0 ≤ a := div_nonneg ht.le (by positivity)
  have ha' : a ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  refine le_trans (expect_le_expect (fun w _ => misses_le A ha' w))
    ((vacant_bound A ha ha' _).trans (exp_le_exp.mpr ?_))
  have hs : ∑ i, fee A q a i = -(r^2/(4*d)) := by
    rw [fee_sum]
    change -a * r + a^2 * d = _
    dsimp [a]
    field_simp
    ring
  rw [hs,neg_le_neg_iff,div_le_div_iff₀ (by positivity) (by positivity)]
  change d * M ≤ B * r^2 at h
  linarith only [h]


end Erdos749.Janson
