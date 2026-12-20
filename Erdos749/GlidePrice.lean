import Erdos749.GlideRates

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Glide

/-- Single-colour price. On the active cone columns are pruned in triples. -/
def Price (l k x y h : ℝ) : Prop :=
  h < x + y → 2*y + 3*x ≤ 2*h + 2*(k-l)

lemma price_of_far {l k x y h : ℝ} (hfar : 2*l ≤ k) (hx : 2*x ≤ h)
    (hx' : 0 ≤ x) (hy : 2*y ≤ k) : Price l k x y h := by
  intro _
  linarith

set_option maxHeartbeats 800000 in
lemma x_price {u l k : ℝ} (hu : 0 ≤ u) (hl : u ≤ l) (hk : k ≤ T*u) :
    Price l k (X u l) (X u k) (P u l) := by
  unfold Price X P
  unfold T w c r at hk
  rcases le_total (l-2*w*u) (c*l+(T-1)*w*u) with a|a
  · rw [min_eq_left a]
    unfold T w c r at a
    rcases max_choice (j*l+r*u) (c*l-w*u) with b|b <;>
      rcases max_choice (j*k+r*u) (c*k-w*u) with f|f <;>
      rw [b, f] <;> unfold w c r <;> (try unfold j) <;> intro ha <;>
      linarith only [hu, hl, hk, ha, a]
  · rw [min_eq_right a]
    unfold T w c r at a
    rcases max_choice (j*l+r*u) (c*l-w*u) with b|b <;>
      rcases max_choice (j*k+r*u) (c*k-w*u) with f|f <;>
      rw [b, f] <;> unfold T w c r <;> (try unfold j) <;> intro ha <;>
      linarith only [hu, hl, hk, ha, a]

lemma y_price {u l k : ℝ} (hu : 0 ≤ u) (hk : T*u ≤ k) :
    Price l k (Y u l) (X (T*u) k) (Q u l) := by
  have b := (y_bound u l).1
  have a := (q_lower u l).2
  have z : X (T*u) k ≤ (r+j)*(T*u)+c*(k-T*u) := by
    unfold X
    rw [max_le_iff]
    unfold T w c r at hk
    unfold T w c r j
    constructor <;> linarith
  unfold Price
  intro h
  generalize Y u l = x, X (T*u) k = y, Q u l = q at *
  unfold T w c r at hk a
  unfold w c r at b
  unfold T w c r j at z
  linarith

lemma x_switch {u l k : ℝ} (hu : 0 ≤ u) (hl : u ≤ l) (ht : l ≤ T*u)
    (hk : T*u ≤ k) (hb : k ≤ T*(T*u)) (ha : P u l < X u l + Y (T*u) k) :
    3*c*l ≤ 2*(1-c)*k ∧ 2*Y (T*u) k + 3*X u l ≤ 2*P u l + 2*(k-l) := by
  by_cases h : 2*l ≤ k
  · refine ⟨?_, price_of_far h (x_room hu hl ht)
      (by linarith [x_lower hu hl]) ?_ ha⟩
    · unfold c
      linarith
    have hu' : 0 ≤ T*u := mul_nonneg (by linarith [T_big]) hu
    have a := y_calm (T*u) k k
    unfold Q at a
    linarith [x_room hu' hk hb, x_lower hu' hk]
  have z : X u l = c*l-w*u := by
    unfold X
    apply max_eq_right
    unfold T w c r at hk
    unfold w c r j
    linarith
  rw [z] at ha ⊢
  obtain ⟨a,b⟩ := y_bound (T*u) k
  generalize Y (T*u) k = y at *
  unfold P at ha ⊢
  unfold T w c r at a b
  unfold j at b
  rcases min_choice (l-2*w*u) (c*l+(T-1)*w*u) with f|f
  · rw [f] at ha ⊢
    unfold w c r at ha ⊢
    constructor <;> linarith only [hu, hl, ha, b]
  · rw [f] at ha
    unfold T w c r at ha
    linarith only [a, ha]

end Erdos749.Glide
