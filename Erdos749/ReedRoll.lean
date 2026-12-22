import Erdos749.ReedWindow

/-!
Product sampling on a finite ground set. Probabilities may differ between
layers. All tests are taken against the same sample.
-/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

variable {V I : Type*}

structure Draw (V : Type*) where
  pool : Finset V
  p : V → ℝ
  pos : ∀ x, 0 ≤ p x
  bound : ∀ x, p x ≤ 1

namespace Draw

variable (D : Draw V)

def weight (S : Finset V) := (∏ x ∈ S, D.p x) * ∏ x ∈ D.pool \ S, (1 - D.p x)

def avg (f : Finset V → ℝ) :=
  ∑ S ∈ D.pool.powerset, D.weight S * f S

theorem weight_pos (S : Finset V) : 0 ≤ D.weight S :=
  mul_nonneg (prod_nonneg fun x _ => D.pos x)
    (prod_nonneg fun x _ => sub_nonneg.mpr (D.bound x))

theorem total : ∑ S ∈ D.pool.powerset, D.weight S = 1 := by
  unfold weight
  rw [← prod_add]
  simp

@[simp] theorem const (c : ℝ) : D.avg (fun _ => c) = c := by
  rw [avg, ← sum_mul, total, one_mul]

theorem mono {f g : Finset V → ℝ} (h : ∀ S ⊆ D.pool, f S ≤ g S) :
    D.avg f ≤ D.avg g :=
  sum_le_sum fun S hS =>
    mul_le_mul_of_nonneg_left (h S (mem_powerset.mp hS)) (D.weight_pos S)

theorem congr {f g : Finset V → ℝ} (h : ∀ S ⊆ D.pool, f S = g S) :
    D.avg f = D.avg g :=
  sum_congr rfl fun S hS => by rw [h S (mem_powerset.mp hS)]

theorem add (f g : Finset V → ℝ) : D.avg (fun S => f S + g S) = D.avg f + D.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem scale (a : ℝ) (f : Finset V → ℝ) :
    D.avg (fun S => a * f S) = a * D.avg f := by
  rw [avg, avg, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem sum (J : Finset I) (f : I → Finset V → ℝ) :
    D.avg (fun S => ∑ i ∈ J, f i S) = ∑ i ∈ J, D.avg (f i) := by
  simp only [avg, Finset.mul_sum]
  rw [sum_comm]

theorem draw (f : Finset V → ℝ) : ∃ S ⊆ D.pool, f S ≤ D.avg f := by
  by_contra! h
  have he : ∃ S ∈ D.pool.powerset, 0 < D.weight S := by
    by_contra! hn
    have := sum_nonpos hn
    rw [total] at this
    norm_num at this
  have hi : D.avg (fun _ => D.avg f) < D.avg f := by
    apply sum_lt_sum
    · exact fun S hS => mul_le_mul_of_nonneg_left
        (h S (mem_powerset.mp hS)).le (D.weight_pos S)
    obtain ⟨S,hS,hp⟩ := he
    exact ⟨S,hS,mul_lt_mul_of_pos_left (h S (mem_powerset.mp hS)) hp⟩
  rw [const] at hi
  exact lt_irrefl _ hi

def win (X S : Finset V) : ℝ := if X ⊆ S then 1 else 0

def chance (X : Finset V) : ℝ := ∏ x ∈ X, D.p x

theorem chance_pos (X : Finset V) : 0 ≤ D.chance X :=
  prod_nonneg fun x _ => D.pos x

theorem chance_le (X : Finset V) : D.chance X ≤ 1 :=
  prod_le_one₀ (fun x _ => D.pos x) (fun x _ => D.bound x)

theorem win_prob {X : Finset V} (hX : X ⊆ D.pool) : D.avg (win X) = D.chance X := by
  let f (x : V) := if x ∈ X then 0 else 1 - D.p x
  have he : D.chance X = ∏ x ∈ D.pool, (D.p x + f x) := by
    have hs : ∏ x ∈ X, D.p x = ∏ x ∈ X, (D.p x + f x) :=
      prod_congr rfl fun x hx => by simp [f,hx]
    exact hs.trans (prod_subset hX fun x _ hx => by simp [f,hx])
  rw [he, prod_add, avg]
  refine sum_congr rfl fun S hS => ?_
  by_cases h : X ⊆ S
  · rw [win, ite_eq_left h, mul_one, weight]
    congr 1
    exact prod_congr rfl fun x hx => by
      have hn : x ∉ X := fun hh => (mem_sdiff.mp hx).2 (h hh)
      simp [f,hn]
  · obtain ⟨x,hx,hxs⟩ := not_subset.mp h
    have hz : ∏ y ∈ D.pool \ S, f y = 0 :=
      prod_eq_zero (mem_sdiff.mpr ⟨hX hx,hxs⟩) (by simp [f,hx])
    simp [win,h,hz]

end Draw

end Erdos749.Reed
