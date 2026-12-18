import Erdos749.ProjectionGrowth
import Erdos749.Threshold

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Projection

variable {F G : Finset ℕ} {p q a b k s D T : ℕ}

/-!
Power saving for the full sumset from a thin modular footprint.
The modulus base need not be prime. Upper natural density, not only
lower density, vanishes under the residue hypothesis.
-/

variable {A : Set ℕ} {C : ℝ}

def classes (A : Set ℕ) (q : ℕ) :=
  (range q).filter fun z => ∃ x ∈ A, x%q = z

def Small (A : Set ℕ) (p a b D : ℕ) :=
  ∀ j : ℕ, (classes A (p^(b*j))).card ≤ D*p^(a*j)

lemma class_limit (A : Set ℕ) (hq : 0 < q) (N : ℕ) :
    modCount (box A N) q ≤ (classes A q).card := by
  apply card_le_card
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),x,(mem_box.mp hx).2,rfl⟩

lemma cap_boxes (hc : GlobalCap A C) (hC : C < (2:ℝ)^(k+1)) (N : ℕ) :
    Cap (box A N) k := by
  intro n
  exact_mod_cast (show (ways (box A N) (box A N) n:ℝ) < 2^(k+1) from
    (hc.box N n).trans_lt hC)

lemma sumset_count (hp : 0 < p) (hD : 0 < D)
    (hc : GlobalCap A C) (hC : C < (2:ℝ)^(k+1)) (hm : Small A p a b D)
    {N : ℕ} (hN : N ≤ (p^extent a b k)^s) :
    preCount (A+A) N ≤ (3^k*(D:ℝ))^2 * ((p:ℝ)^(2*cost a b k))^s := by
  have hf : box A N ⊆ range (p^(extent a b k*s)) := by
    rw [pow_mul]
    exact (box_range _ _).trans (range_mono hN)
  have he := finite_projection hp hD hf (cap_boxes hc hC N)
    (fun j => (class_limit A (pow_pos hp (b*j)) N).trans (hm j))
  refine (sumset_upper A N).trans ?_
  have hu : preCount A N ≤ (3:ℝ)^k * D * (p:ℝ)^(cost a b k*s) := by
    unfold preCount
    exact_mod_cast he
  refine (pow_le_pow_left₀ (preCount_nn _ _) hu 2).trans_eq ?_
  rw [mul_pow,← pow_mul,← pow_mul,mul_comm (cost a b k*s) 2,mul_assoc]

lemma nat_log_limit (hp : 1 < p) : Tendsto (Nat.log p) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (p^n)] with m hm h
  exact (Nat.le_log_iff_pow_le hp hm.ne').mpr h

lemma geometric_zero {u v : ℕ} (hp : 1 < p) (hu : u < v)
    {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (B : ℝ) (hb : 0 ≤ B)
    (h : ∀ n s : ℕ, n ≤ (p^v)^s → f n ≤ B * ((p:ℝ)^u)^s) :
    Tendsto (fun n : ℕ => f n / n) atTop (nhds 0) := by
  have hv : 1 < p^v := one_lt_pow₀ hp (by omega)
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  have hp₀ : (0:ℝ) < p := by linarith
  let r := (p:ℝ)^u / (p:ℝ)^v
  have hr : r < 1 := (div_lt_one (by positivity)).mpr (pow_lt_pow_right₀ hp' hu)
  have hz : Tendsto (fun n => B*(p:ℝ)^u * r^(Nat.log (p^v) n)) atTop (nhds 0) := by
    have hu := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ r by unfold r; positivity)
      hr).comp (nat_log_limit hv)
    simpa only [mul_zero,Function.comp_def] using hu.const_mul (B*(p:ℝ)^u)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hz (Eventually.of_forall fun n => div_nonneg (hf n) (Nat.cast_nonneg _)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  let j := Nat.log (p^v) n
  have hlo : ((p:ℝ)^v)^j ≤ n := by exact_mod_cast Nat.pow_log_le_self (p^v) hn.ne'
  have hhi := h n (j+1) (Nat.lt_pow_succ_log_self hv n).le
  refine (div_le_div₀ (by positivity) hhi (by positivity) hlo).trans_eq ?_
  change B*((p:ℝ)^u)^(j+1) / ((p:ℝ)^v)^j = B*(p:ℝ)^u * r^j
  rw [pow_succ',mul_assoc,show r = (p:ℝ)^u / (p:ℝ)^v by rfl,div_pow]
  ring

theorem density_zero (hp : 1 < p) (hD : 0 < D)
    (hc : GlobalCap A C) (hC : C < (2:ℝ)^(k+1)) (hm : Small A p a b D)
    (hg : 2*cost a b k < extent a b k) :
    Tendsto (fun N => (A+A).partialDensity Set.univ N) atTop (nhds 0) := by
  simp only [partial_eq]
  exact geometric_zero hp hg (preCount_nn _) ((3^k*(D:ℝ))^2) (sq_nonneg _)
    (fun _ _ hN => sumset_count (by omega) hD hc hC hm hN)

theorem residue_obstruction (hp : 1 < p) (hD : 0 < D)
    (hc : GlobalCap A C) (hC : C < (2:ℝ)^(k+1))
    (hm : Small A p (3^k+1) (2*3^k) D) :
    (A+A).upperDensity = 0 :=
  (density_zero hp hD hc hC hm (critical_gap k)).limsup_eq

end Erdos749.Projection
