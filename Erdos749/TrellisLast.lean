import Erdos749.TrellisMiddle

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis


open scoped BigOperators
open Function Submodule Module
variable {K A V : Type} {p d : ℕ}

def rate (p : ℕ) (s : Finset V) : ℝ := 6 * quota p s / (p : ℝ)^2500

lemma rate_eq (hp : 0 < p) (s : Finset V) :
    rate p s = 6 * max (1/(p : ℝ)) (s.card / (p : ℝ)^2500) := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp
  have hm : Monotone fun z : ℝ => z/(p : ℝ)^2500 :=
    fun _ _ h => div_le_div_of_nonneg_right h (by positivity)
  rw [rate, quota, mul_div_assoc, hm.map_max]
  have he : (p : ℝ)^2499 / (p : ℝ)^2500 = 1/(p : ℝ) := by
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_succ]
  rw [he]

lemma limit_pos (d : ℕ) : 0 < limit d := by unfold limit degree; positivity

variable [Field K] [Fintype K] [AddCommGroup V] [Module K V] [AddCommGroup A] [Fintype A]
  {s : Finset V} {D : Finset A} {F : V → A}

lemma plane_card (K : Type) [Field K] [Fintype K] (d : ℕ) :
    Fintype.card (Plane K d) = Fintype.card K ^ (d+d) := by
  simp [Plane, Vec, pow_add]

lemma last_light (hp : 0 < p) (hK : Fintype.card K = p)
    (H : V →ₗ[K] Plane K 1125) (hi : Injective fun x => (F x, H x))
    (hf : ∀ a, finrank K (span K (cell s F a : Set V)) ≤ 1125)
    (t : A × Plane K 1125) (ht : narrow p s F D t.1) :
    Light (fun w : A → Plane K 1125 =>
      hits s (back (fun x => (F x, H x)) t) (attachRows D (graph K 1125) w))
      (limit 1125) (rate p s) := by
  have hb : (0 : ℝ) < limit 1125 := Nat.cast_pos.mpr (limit_pos _)
  change Light (fun w =>
    hits s (fun x => (back F t.1 x,back H t.2 x)) (attachRows D (graph K 1125) w)) _ _
  apply Light.weaken (rows_light hb ?_) hb
  · rw [graph_card, plane_card, hK, Nat.cast_pow, Nat.cast_pow]
    exact fraction (by exact_mod_cast hp : 0 < (p : ℝ)) 1375 1125 _ _ ht
  · intro a b
    exact gain_le hb.le (Nat.cast_le.mpr (row_flat H hi hf t.1 a t.2 b))

end Erdos749.Trellis
