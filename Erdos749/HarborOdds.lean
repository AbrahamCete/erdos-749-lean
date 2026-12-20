import Erdos749.HarborCount

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Harbor
open Trellis

open scoped BigOperators
variable {Ω Γ ι : Type} [Fintype Ω] [Fintype Γ] {P : Ω → Γ → Prop} {a b u : ℝ}

lemma avg_pair (f : Ω → Γ → ℝ) :
    (𝔼 w : Ω × Γ, f w.1 w.2) = 𝔼 x, 𝔼 y, f x y := by
  simp only [expect_eq_sum_div_card, div_eq_mul_inv, ← Finset.sum_mul, card_univ,
    Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, mul_inv_rev, mul_assoc]

lemma avg_right [Nonempty Ω] (h : ∀ x, Safe (P x) a) :
    Safe (fun w : Ω × Γ => P w.1 w.2) a := by
  unfold Safe prob
  rw [avg_pair (fun x y => tick (¬ P x y))]
  simpa using avg_le (g := fun _ => a) (fun x =>
    show (𝔼 y, tick (¬ P x y)) ≤ a from h x)

lemma avg_left [Nonempty Γ] (h : ∀ y, Safe (fun x => P x y) a) :
    Safe (fun w : Ω × Γ => P w.1 w.2) a := by
  unfold Safe prob
  rw [avg_pair (fun x y => tick (¬ P x y)), avg_comm]
  simpa using avg_le (g := fun _ => a) (fun y =>
    show (𝔼 x, tick (¬ P x y)) ≤ a from h y)

lemma left_light [Nonempty Γ] (X : Ω → Γ → ℝ)
    (h : ∀ y, Light (fun x => X x y) b u) :
    Light (fun w : Ω × Γ => X w.1 w.2) b u := by
  intro t ht
  rw [avg_pair (fun x y => exp (t * X x y / b)), avg_comm]
  simpa using avg_le (g := fun _ => exp ((exp t - 1)*u/b)) (fun y => h y t ht)

lemma smaller {X Y : Ω → ℝ} (hb : 0 < b) (h : Light X b u) (hp : ∀ w, Y w ≤ X w) :
    Light Y b u := by
  intro t ht
  apply le_trans _ (h t ht)
  apply avg_le
  intro w
  exact exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hp w) ht) hb.le)

lemma tail_budget {M t : ℝ} {X : Ω → ℝ} (ht : 0 < t) (hb : 0 < b)
    (h : Light X b u) (hu : 0 ≤ u) (he : exp t * u ≤ M) :
    Safe (fun w => X w ≤ (1+20*b)*M/t) (exp (-20*M)) := by
  refine (h.tail hb ht.le _).weaken (exp_le_exp.mpr ((div_le_iff₀ hb).mpr ?_))
  rw [mul_div_cancel₀ _ ht.ne']
  nlinarith


lemma exponential_menu {M : ℝ} (hM : 1 ≤ M) (s : Finset ι)
    (hs : (s.card : ℝ) ≤ exp (10*M)) (p : ι → Ω → Prop)
    (h : ∀ i ∈ s, Safe (p i) (exp (-20*M))) :
    Safe (fun w => ∀ i ∈ s, p i w) (1/8) := by
  refine (safe_each s p h).weaken ((mul_le_mul_of_nonneg_right hs (exp_pos _).le).trans ?_)
  rw [← exp_add, show 10*M + -20*M = -(10*M) by ring, exp_neg, one_div]
  exact inv_anti₀ (by norm_num : (0:ℝ) < 8) (by linarith [add_one_le_exp (10*M)])

end Erdos749.Harbor
