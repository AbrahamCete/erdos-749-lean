import Erdos749.CoralMonic

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

variable {a b d h i j k l m n p r s t u v w D M N : ℕ}

open Polynomial Orchard

namespace Pace
variable (q : Pace)

lemma zpow_sum' (x : F) (hx : x ≠ 0) (f : ℕ → ℤ) (s : Finset ℕ) :
    x ^ (∑ i ∈ s, f i) = ∏ i ∈ s, x ^ f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [sum_insert h,prod_insert h,zpow_add₀ hx,ih]

lemma action_lift {x : ℕ → F} (hx : lift x ≠ 0) (P : ℤ[X]) :
    q.action P (lift x) = lift (fun i => x i ^ P.eval ((3:ℤ)^q.step i)) := by
  unfold action
  let f (k i : ℕ) := orbit 3 (q.step i*k) (x i) ^ P.coeff k
  have he (k : ℕ) : q.turn k (lift x) ^ P.coeff k = lift (f k) :=
    (Germ.coe_pow _ _).symm
  simp_rw [he]
  rw [← map_prod]
  apply lift_eq.mpr
  filter_upwards [lift_ne.mp (show lift x ≠ lift 0 from hx)] with i hi
  change x i ≠ 0 at hi
  rw [Finset.prod_apply,Polynomial.eval_eq_sum_range,zpow_sum' _ hi]
  apply prod_congr rfl
  intro j hj
  rw [mul_comm (P.coeff j),zpow_mul,← pow_mul,
    show (3:ℤ)^(q.step i*j) = (↑((3:ℕ)^(q.step i*j)) : ℤ) by norm_cast,
    zpow_natCast]
  simp only [f,orbit,iterateFrobenius_def]

lemma action_mul_poly {x : S} (hx : x ≠ 0) (P Q : ℤ[X]) :
    q.action (P*Q) x = q.action Q (q.action P x) := by
  obtain ⟨f,rfl⟩ := repr x
  rw [action_lift _ hx,action_lift _ hx]
  have hn := q.action_ne P hx
  rw [action_lift _ hx] at hn
  rw [action_lift _ hn]
  simp only [Polynomial.eval_mul,zpow_mul]

lemma action_one (x : S) : q.action 1 x = x := by
  simp [action,turn_zero]

lemma action_cell {x : S} (hx : x ∈ q.field d) (P : ℤ[X]) :
    q.action P x ∈ q.field d := by
  apply Subfield.prod_mem; intro i _
  apply Subfield.zpow_mem
  rw [mem,← turn_add,add_comm,turn_add,q.mem.mp hx]

lemma action_top {x : S} (hx : x ≠ 0) (h : x ∈ q.field d) :
    q.action (X^d - 1) x = 1 := by
  obtain ⟨f,rfl⟩ := repr x
  rw [action_lift _ hx]
  change _ = lift 1
  apply lift_eq.mpr
  filter_upwards [q.fixed.mp h,lift_ne.mp (show lift f ≠ lift 0 from hx)] with i hi hi'
  change f i ≠ 0 at hi'
  have he := in_cell.mp hi
  rw [orbit,iterateFrobenius_def] at he
  rw [Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_pow,Polynomial.eval_X,
    ← pow_mul,zpow_sub₀ hi', zpow_one,
    show (3:ℤ)^(q.step i*d) = (↑((3:ℕ)^(q.step i*d)) : ℤ) by norm_cast,
    zpow_natCast,he,div_self hi']
  rfl

end Pace

end Erdos749.Coral
