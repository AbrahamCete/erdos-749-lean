import Erdos749.SoundRisk

/-! Simultaneous one-point and matching bounds, in units of log probability. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators

open Draw Real
variable {V I : Type*} {D : Draw V} {G : Finset I} {U : I → Finset V}
    {X : Finset V} {p : ℝ} {a b k : ℕ}

lemma Safe.chips (h : ∀ i ∈ G, U i ⊆ D.pool)
    (ht : 0 < k) (hm : (4:ℝ)^k * D.mass G U ≤ a)
    (b : ℕ) :
    Safe D (fun S => ∀ J ∈ lists G U, (∀ i ∈ J, U i ⊆ S) →
      k * #J ≤ b + a) (exp (-b)) := by
  apply (Safe.fee (t:=k) (by positivity) h b).weaken
  intro S _ hs J hj hn
  have he : exp k - 1 ≤ (4:ℝ)^k := by
    refine (sub_le_self _ zero_le_one).trans ?_
    exact_mod_cast Scale.exp_bound k
  have hp : 0 ≤ D.mass G U := sum_nonneg fun _ _ => D.chance_pos _
  have hx := (hs J hj hn).le.trans
    (add_le_add_right ((mul_le_mul_of_nonneg_right he hp).trans hm) (b:ℝ))
  exact_mod_cast hx

variable [DecidableEq V]

lemma singleton_list (S X : Finset V) : S ∩ X ∈ lists X (fun x => {x}) := by
  refine (mem_lists _ _).mpr ⟨inter_subset_right,?_⟩
  exact fun _ _ _ _ he => disjoint_singleton.mpr he

omit [DecidableEq V] in
lemma singleton_mass (hp : ∀ x ∈ X, D.p x ≤ p) :
    D.mass X (fun x => {x}) ≤ #X * p := by
  rw [mass,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x hx
  simpa [chance] using hp x hx

theorem Safe.single (hx : X ⊆ D.pool) (hp : ∀ x ∈ X, D.p x ≤ p) (L : ℝ) :
    Safe D (fun S => (#(S ∩ X) : ℝ) ≤ L + 3 * (#X * p)) (exp (-L)) := by
  apply (Safe.fee (D:=D) (U:=fun x => {x}) (G:=X) zero_le_one
    (fun _ hx' => singleton_subset_iff.mpr (hx hx')) L).weaken
  intro S _ hs
  have he := hs _ (singleton_list S X) fun _ hh => singleton_subset_iff.mpr (mem_inter.mp hh).1
  rw [one_mul] at he
  refine he.le.trans (add_le_add_right ?_ _)
  have hn : 0 ≤ D.mass X (fun x => {x}) := sum_nonneg fun _ _ => D.chance_pos _
  exact (mul_le_mul_of_nonneg_right (by linarith [exp_one_lt_d9] : exp 1 - 1 ≤ 3) hn).trans
    (mul_le_mul_of_nonneg_left (singleton_mass hp) (by norm_num))

theorem Safe.individual (hx : X ⊆ D.pool) (hp : ∀ x ∈ X, D.p x ≤ p)
    (ht : 0 < k) (hm : (4:ℝ)^k * (#X * p) ≤ a) (b : ℕ) :
    Safe D (fun S => k * #(S ∩ X) ≤ b + a) (exp (-b)) := by
  have hh := (mul_le_mul_of_nonneg_left (singleton_mass hp)
    (by positivity : 0 ≤ (4:ℝ)^k)).trans hm
  apply (Safe.chips (U:=fun x => {x}) (G:=X)
    (fun _ hx' => singleton_subset_iff.mpr (hx hx')) ht hh b).weaken
  exact fun S _ hs => hs _ (singleton_list S X) fun _ hj =>
    singleton_subset_iff.mpr (mem_inter.mp hj).1

lemma Safe.enough {n : ℕ} (h : b ≤ n) : exp (-(n:ℝ)) ≤ exp (-(b:ℝ)) :=
  exp_le_exp.mpr (by exact_mod_cast neg_le_neg (Nat.cast_le (α:=ℝ) |>.mpr h))

omit [DecidableEq V] in
lemma select_tiny {P : Finset V → Prop} (hp : ∀ S ⊆ D.pool, P S) (b : ℕ) :
    Safe D P (exp (-b)) := by
  apply Safe.by_cost (f:=fun _ => 0)
  · rw [D.const]
    exact (exp_pos _).le
  · exact fun _ _ => le_rfl
  · exact fun S hS _ => hp S hS

end Erdos749.Sound
