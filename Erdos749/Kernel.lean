import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Real Finset

/-!
# A cubic kernel for the additive fourth moment

Coordinates are positive, with an integer `a` encoded by the real number
`a + 1`. The two slots of the kernel are intentionally asymmetric.
-/

noncomputable section

namespace Erdos749

abbrev ray : Measure ℝ := volume.restrict (Set.Ioi 0)

lemma moment (n : ℕ) {m : ℝ} (hm : 0 < m) :
    (∫ t, t ^ n * exp (-(m * t)) ∂ray) = (n.factorial : ℝ) / m ^ (n + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi
    (by positivity : 0 < (n : ℝ) + 1) hm
  rw [add_sub_cancel_right, Gamma_nat_eq_factorial, ← Nat.cast_succ, rpow_natCast] at h
  simp_rw [rpow_natCast] at h
  rw [h, div_pow, one_pow, one_div, mul_comm, div_eq_mul_inv]

lemma moment_int (n : ℕ) {m : ℝ} (hm : 0 < m) :
    Integrable (fun t => t ^ n * exp (-(m * t))) ray := by
  by_contra hn
  have h := moment n hm
  rw [integral_undef hn] at h
  exact (ne_of_gt (by positivity : 0 < (n.factorial : ℝ) / m ^ (n + 1))) h.symm

def W (x y : ℝ) : ℝ := 13 - 2*x + 10*y - 2*y^2 - 6*x*y + 4*x*y^2

def wave (x y t : ℝ) : ℝ := W (t*x) (t*y) * exp (-((x+y)/2*t))

def coeff (x y : ℝ) : Fin 4 → ℝ
  | 0 => 13
  | 1 => -2*x + 10*y
  | 2 => -2*y^2 - 6*x*y
  | 3 => 4*x*y^2

lemma expand_W (x y t : ℝ) :
    W (t*x) (t*y) = ∑ i : Fin 4, coeff x y i * t ^ i.val := by
  simp [Fin.sum_univ_succ, coeff, W]
  ring

def kernel (x y u v : ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    coeff x y i * coeff u v j * ((i.val + j.val).factorial : ℝ)

def mid (x y u v : ℝ) := (x+y+u+v)/2

def pairMoment (x y u v : ℝ) : ℝ :=
  let m := mid x y u v
  kernel (x/m) (y/m) (u/m) (v/m) / m

lemma wave_expand (x y u v : ℝ) :
    (fun t => wave x y t * wave u v t) =
    fun t => ∑ i : Fin 4, ∑ j : Fin 4, (coeff x y i * coeff u v j) *
      (t ^ (i.val + j.val) * exp (-(mid x y u v * t))) := by
  funext t
  unfold wave
  rw [mul_mul_mul_comm, ← exp_add, show -((x+y)/2*t) + -((u+v)/2*t) =
    -(mid x y u v*t) by unfold mid; ring, expand_W, expand_W]
  simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, pow_add]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma wave_int {x y u v : ℝ} (hm : 0 < mid x y u v) :
    Integrable (fun t => wave x y t * wave u v t) ray := by
  rw [wave_expand]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (moment_int _ hm).const_mul _

lemma coeff_scale (x y m : ℝ) (i : Fin 4) :
    coeff (x/m) (y/m) i = coeff x y i / m ^ i.val := by
  fin_cases i <;> norm_num [coeff, div_eq_mul_inv] <;> ring

lemma wave_integral {x y u v : ℝ} (hm : 0 < mid x y u v) :
    (∫ t, wave x y t * wave u v t ∂ray) = pairMoment x y u v := by
  rw [wave_expand]
  simp only [pairMoment, kernel, Finset.sum_div]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    (moment_int (i.val + j.val) hm).const_mul _)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (moment_int (i.val + j.val) hm).const_mul _)]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, moment _ hm, coeff_scale, coeff_scale, pow_succ, pow_add]
  ring

/-- The factor left after the antisymmetric shift has been removed. -/
def defect (h g w : ℝ) : ℝ :=
  (120*h^2+186)*(g-w) + 1440*g*h*w - 324*h*(g+w) - 12*h^3 + 85*h

def average (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y u v : ℝ) : ℝ :=
  (f x y u v + f v y u x + f x u y v + f v u y x) / 4

set_option maxHeartbeats 2400000 in
/-- Average over the two independent reversals of the *sums* x+v and u+y. -/
theorem certificate (x y u v h : ℝ) (hx : x+v = 1+h) (hy : u+y = 1-h) :
    average kernel x y u v = 315 - 2*h*defect h (x*v) (u*y) := by
  rw [show v = 1+h-x by linarith, show u = 1-h-y by linarith]
  norm_num [average, kernel, coeff, Fin.sum_univ_succ, Nat.factorial, defect]
  ring

lemma defect_bound {h g w : ℝ} (hh : |h| ≤ 1) (hg : |g| ≤ 4) (hw : |w| ≤ 4) :
    |defect h g w| ≤ 30000 := by
  have s : |g-w| ≤ 4+4 := (abs_sub _ _).trans (add_le_add hg hw)
  have a : |g+w| ≤ 4+4 := (abs_add_le _ _).trans (add_le_add hg hw)
  have b : |120*h^2+186| ≤ 120*1^2+186 := by
    rw [abs_of_nonneg (by positivity)]
    rw [← sq_abs h]
    gcongr
  unfold defect
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_sub _ _) _).trans
  apply (add_le_add_left (add_le_add_left (abs_sub _ _) _) _).trans
  apply (add_le_add_left (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _) _).trans
  simp only [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1440),
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 324), abs_of_nonneg (by norm_num : (0:ℝ) ≤ 12),
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 85)]
  calc
    _ ≤ (120*1^2+186)*(4+4) + 1440*4*1*4 + 324*1*(4+4) + 12*1^3 + 85*1 := by gcongr
    _ ≤ (30000 : ℝ) := by norm_num

lemma normalized (x y u v m : ℝ) (hm : m = mid x y u v) :
    average pairMoment x y u v =
      average kernel (x/m) (y/m) (u/m) (v/m) / m := by
  have m1 : mid v y u x = m := by rw [hm]; unfold mid; ring
  have m2 : mid x u y v = m := by rw [hm]; unfold mid; ring
  have m3 : mid v u y x = m := by rw [hm]; unfold mid; ring
  simp only [average, pairMoment, m1, m2, m3, ← hm]
  ring

lemma exact_moment {x y u v m : ℝ} (hm : 0 < m)
    (hx : x+v = m) (hy : u+y = m) :
    average pairMoment x y u v = 315 / m := by
  rw [normalized _ _ _ _ m (by unfold mid; linarith), certificate _ _ _ _ 0
    (by rw [← add_div, hx, div_self hm.ne', add_zero])
    (by rw [← add_div, hy, div_self hm.ne', sub_zero])]
  ring

/-- A fixed smoothing width incurs only a summable second-order error. -/
theorem shifted_moment {x y u v s H : ℝ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (h₁ : x+v ≤ s) (h₂ : u+y ≤ s) (h₃ : s ≤ x+v+H) (h₄ : s ≤ u+y+H) :
    315 / s - (30000*H*(H+1)^2) / s^2 ≤ average pairMoment x y u v := by
  let m := mid x y u v
  have hm : 1 ≤ m := by unfold m mid; linarith
  have ms : m ≤ s := by unfold m mid; linarith
  have mp : 0 < m := by linarith
  have sp := mp.trans_le ms
  have hp : 0 ≤ H := by linarith
  have ms' : s ≤ (H+1)*m := by
    have : s ≤ m+H := by unfold m mid; linarith
    nlinarith
  let h := (x+v-(u+y))/(2*m)
  have he : 2*h*m = x+v-(u+y) := by unfold h; field_simp
  have hA : x/m+v/m = 1+h := by
    rw [← add_div, div_eq_iff mp.ne']
    have em : 2*m = x+y+u+v := by unfold m mid; ring
    nlinarith
  have hB : u/m+y/m = 1-h := by
    rw [← add_div, div_eq_iff mp.ne']
    have em : 2*m = x+y+u+v := by unfold m mid; ring
    nlinarith
  have hn : |h| ≤ 1 := by
    have x0 : 0 ≤ x/m+v/m := by
      have : 0 ≤ x := by linarith
      have : 0 ≤ v := by linarith
      positivity
    have y0 : 0 ≤ u/m+y/m := by
      have : 0 ≤ u := by linarith
      have : 0 ≤ y := by linarith
      positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have pairBound (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hs : a/m+b/m ≤ 2) :
      |a/m*(b/m)| ≤ 4 := by
    have a0 : 0 ≤ a/m := div_nonneg (by linarith) mp.le
    have b0 : 0 ≤ b/m := div_nonneg (by linarith) mp.le
    rw [abs_of_nonneg (mul_nonneg a0 b0)]
    nlinarith
  have B := defect_bound hn (pairBound x v hx hv (by linarith [(abs_le.mp hn).2]))
    (pairBound u y hu hy (by linarith [(abs_le.mp hn).1]))
  rw [normalized _ _ _ _ m rfl, certificate _ _ _ _ h hA hB, sub_div]
  refine sub_le_sub (div_le_div_of_nonneg_left (by norm_num) mp ms) ?_
  have hlim : |2*h| ≤ H/m := by
    rw [le_div_iff₀ mp, ← abs_of_pos mp, ← abs_mul, he]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    _ ≤ (H/m * 30000)/m := by
      apply div_le_div_of_nonneg_right _ mp.le
      exact (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    _ = 30000*H/m^2 := by ring
    _ ≤ 30000*H*(H+1)^2/s^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc (30000*H), ← mul_pow]
      gcongr

end Erdos749
