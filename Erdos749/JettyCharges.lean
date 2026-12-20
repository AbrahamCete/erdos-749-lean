import Erdos749.JettyDues

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Jetty
open Trellis Harbor Splice Timber

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}
variable {L Q C : ℕ} {u v : Bool} {P : Shell n k} {R : Shell l j}
variable {U V : Word n} {Y : Finset ℕ}

variable {K : ℕ → ℕ}
variable {F : Fleet K} {z : Word n}

variable {b₀ B : ℝ}

def levy (b₀ : ℝ) (L : ℕ) := priceFactor b₀ * (36992*L)

lemma levy_nonneg (hb : 0 < b₀) (L : ℕ) : 0 ≤ levy b₀ L := by
  unfold levy priceFactor
  positivity

lemma Watched.cost {t X : ℝ} (hw : Watched F P b₀ a b t)
    (h : Ready n L B) (hF : earlier L F n)
    (hb : 0 < b₀) (ht : 0 < t) (hd : Unroll n a b d)
    (hx : log (lane n).width * (d:ℝ) ≤ t*X) (z : Word n) :
    ((traffic F P a b z).card:ℝ) ≤ levy b₀ L * tempo (lane n).width * X := by
  apply (Nat.cast_le.mpr (traffic_bound h.old hF hd P z)).trans
  push_cast
  apply (mul_le_mul_of_nonneg_right (hw _) (by positivity)).trans
  have hh : (d:ℝ) / t ≤ X / log (lane n).width :=
    (div_le_div_iff₀ ht h.log_pos).mpr (by linarith)
  have he := mul_le_mul_of_nonneg_left hh
    (mul_nonneg (levy_nonneg hb L) (Nat.cast_nonneg (α:=ℝ) (lane n).width))
  simp only [levy,tempo,div_eq_mul_inv] at he ⊢
  linarith only [he]

lemma Forward.mid (hf : Forward F P b₀) (h : Ready n L B) (hF : earlier L F n)
    (hb : 0 < b₀) (z : Word n) :
    (∑ j ∈ hops n, ((traffic F P (rung n j) (stop n j) z).card:ℝ)) ≤
      levy b₀ L * tempo (lane n).width * 160000 := by
  have hm := mul_nonneg (levy_nonneg hb L) h.clock_pos.le
  calc
    _ ≤ ∑ j ∈ hops n, levy b₀ L * tempo (lane n).width *
        (80000*(1/(((j:ℝ)+1)^2))) := by
      exact sum_le_sum fun j hj => (hf.middle j hj).cost h hF hb
        (later_pos (rung_min ..)) (mid_roll h.old j) (h.center_dues j) z
    _ ≤ _ := by
      rw [← mul_sum, ← mul_sum]
      apply mul_le_mul_of_nonneg_left _ hm
      have hh : ∑ j ∈ hops n, 1/(((j:ℝ)+1)^2) ≤ 2 :=
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
          (inverse_square n)
      linarith

theorem near_count (hf : Forward F P b₀) (h : Ready n L B) (hF : earlier L F n)
    (hb : 0 < b₀) (z : Word n) :
    ((near F P z).card:ℝ) ≤ 200002 * levy b₀ L * tempo (lane n).width := by
  have hi := hf.inner.cost h hF hb (half_pos h.log_pos) (inner_roll h.old)
    (X:=2) (by unfold firstTilt;push_cast;linarith) z
  have ho := hf.outer.cost h hF hb (later_pos (radius_le h)) (outer_roll h.old)
    h.outer_dues z
  apply (Nat.cast_le.mpr (near_size F P z)).trans
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_sum]
  linarith [hf.mid h hF hb z]

end Erdos749.Jetty
