import Erdos749.KeelWatch
import Erdos749.KeelNear

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Keel
open Trellis Harbor Splice Timber Page

open scoped BigOperators
open Function
variable {a b c d e f g i j k l m n p q r s t u v w x y z L Q C : ℕ}


open Jetty (Ready Near indices index_mem pivot pivot_good crossing gate rung stop hops firstTilt
  laterTilt priceFactor chance charge toll levy)

variable {P : Plate n} {R : Plate l} {F : Fleet}
  {U V : Word n} {iₙ : Mark n} {jₗ : Mark l} {Y : Finset ℕ}
open Jetty (sum_val unique_residue lift_fibre)
variable {B b₀ : ℝ} {z : Word n}
variable {W : Zone}
open Jetty (fill fill_eq)

open Jetty (levy_nonneg later_pos rung_min farFee)

lemma Watched.cost {t X : ℝ} (hw : Watched F P b₀ W t)
    (h : Ready n L B) (hF : earlier L F n)
    (hb : 0 < b₀) (ht : 0 < t) (hd : Good n W)
    (hx : log (lane n).width * (W.turn:ℝ) ≤ t*X) (z : Word n) :
    ((traffic F P W z).card:ℝ) ≤ levy b₀ L * tempo (lane n).width * X := by
  apply (Nat.cast_le.mpr (traffic_bound h.old hF hd P z)).trans
  push_cast
  apply (mul_le_mul_of_nonneg_right (hw _) (by positivity)).trans
  have hh : (W.turn:ℝ) / t ≤ X / log (lane n).width :=
    (div_le_div_iff₀ ht h.log_pos).mpr (by linarith)
  have he := mul_le_mul_of_nonneg_left hh
    (mul_nonneg (levy_nonneg hb L) (Nat.cast_nonneg (α:=ℝ) (lane n).width))
  simp only [levy,tempo,div_eq_mul_inv] at he ⊢
  linarith only [he]

lemma Forward.mid (hf : Forward F P b₀) (h : Ready n L B) (hF : earlier L F n)
    (hb : 0 < b₀) (z : Word n) :
    (∑ j ∈ hops n, ((traffic F P (middleZone n j) z).card:ℝ)) ≤
      levy b₀ L * tempo (lane n).width * 160000 := by
  have hm := mul_nonneg (levy_nonneg hb L) h.clock_pos.le
  calc
    _ ≤ ∑ j ∈ hops n, levy b₀ L * tempo (lane n).width *
        (80000*(1/(((j:ℝ)+1)^2))) := by
      exact sum_le_sum fun j hj => (hf.middle j hj).cost h hF hb
        (later_pos (rung_min ..)) (middle_good h.old hj) (h.center_dues j) z
    _ ≤ _ := by
      rw [← mul_sum, ← mul_sum]
      apply mul_le_mul_of_nonneg_left _ hm
      have hh : ∑ j ∈ hops n, 1/(((j:ℝ)+1)^2) ≤ 2 :=
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
          (inverse_square n)
      linarith

lemma outer_dues (h : Ready n L B) :
    log (lane n).width * (purse n:ℝ) ≤ laterTilt (pitch n) * 40000 := by
  have he := mul_le_mul_of_nonneg_right h.log_cash (Nat.cast_nonneg (α:=ℝ) (purse n))
  unfold laterTilt
  rw [div_mul_cancel₀ _ (by norm_num)]
  exact he.trans (by rw [← sq];exact_mod_cast pitch_budget h)

lemma Forward.last (hf : Forward F P b₀) (h : Ready n L B) (hF : earlier L F n)
    (hb : 0 < b₀) (z : Word n) :
    (∑ s ∈ slots n, ((traffic F P (Keel.outer n s) z).card:ℝ)) ≤
      ((lag:ℝ)+1) * (levy b₀ L * tempo (lane n).width * 40000) := by
  apply le_trans (b := ∑ _s ∈ slots n, levy b₀ L * tempo (lane n).width * 40000)
  · exact sum_le_sum fun s hs => (hf.outer s hs).cost h hF hb
      (later_pos (pitch_radius h)) (outer_good h.old hs) (outer_dues h) z
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast slots_card n)
    (mul_nonneg (mul_nonneg (levy_nonneg hb _) h.clock_pos.le) (by norm_num))

def factor : ℝ := 160002 + 40000*((lag:ℝ)+1)

theorem near_count (hf : Forward F P b₀) (h : Ready n L B) (hF : earlier L F n)
    (hb : 0 < b₀) (z : Word n) :
    ((near F P z).card:ℝ) ≤ factor * levy b₀ L * tempo (lane n).width := by
  have hi := hf.inner.cost h hF hb (half_pos h.log_pos) (center_good h)
    (X:=2) (by change _ * ((1:ℕ):ℝ) ≤ _; unfold firstTilt; push_cast; linarith) z
  apply (Nat.cast_le.mpr (near_size hF P z)).trans
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_sum,Nat.cast_sum]
  unfold factor
  linarith only [hi,hf.mid h hF hb z,hf.last h hF hb z]

lemma self_price (h : Ready n L B)
    (hc : ∀ i j, Bound (P i) (P j) C) (z : Word n) :
    (mixed (store P) (store P) z : ℝ) ≤
      32*C*tempo (lane n).width := by
  apply (Nat.cast_le.mpr (store_bound h.old hc z)).trans
  push_cast
  have hh : (copies n:ℝ) ≤ (purse n:ℝ)^3 := by exact_mod_cast copies_few h.old
  calc
    _ ≤ 2*(purse n:ℝ)^3*(2*(purse n:ℝ)^3*(8*C*purse n)) := by gcongr
    _ = 32*C*(purse n:ℝ)^7 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h.small (by positivity)

lemma far_price (h : Ready n L B) (hF : earlier L F n)
    (hb : 0 < b₀) (hs : Scale (lane n) (copies n) B)
    (hp : Regular (stamp P) (office n) L) (hc : Clear F n (32*b₀)) (z : Word n) :
    ((far F P z).card:ℝ) ≤ farFee L b₀ * tempo (lane n).width := by
  apply (far_count (by positivity : 0 < 32*b₀) h.old hs hp hF hc z).trans
  unfold farFee
  rw [mul_assoc (36*L:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he := mul_le_mul_of_nonneg_left h.distant (by positivity : 0 ≤ 16*(32*b₀)*68)
  linarith [h.unit]

end Erdos749.Keel
