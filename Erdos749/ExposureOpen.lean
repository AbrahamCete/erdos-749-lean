import Erdos749.ExposureDensity

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Exposure

/-! The limiting criterion is interior feasibility of the *scalar*
Poisson factorial law. It is enough for the full marked vertex lift:
the hypergeometric moments are continuous in rescaled counts. -/

variable {m l r k g : ℕ} {u : ℝ}

def body (k g : ℕ) (u : ℝ) :=
  convexHull ℝ (↑((range g).image (Cubic.row k u)) : Set (Fin k → ℝ))

structure OpenLaw (k g : ℕ) (u : ℝ) : Prop where
  order : 0 < k
  pos : 0 < u
  room : body k g u ∈ 𝓝 (0 : Fin k → ℝ)

def error (k : ℕ) (u : ℝ) (f : ℕ → ℝ) : Fin k → ℝ := fun i =>
  f (i.val+1) - u*f i.val

lemma OpenLaw.transfer (o : OpenLaw k g u) (hl : g ≤ l) (hr : g ≤ r)
    (hm : l+r ≤ m) (h : error k u (hyper m l r) ∈ body k g u) :
    ∃ p, Counts k g m l r 0 p := by
  obtain ⟨q,hq,hs,hc⟩ := Finset.mem_convexHull.mp h
  have hi := (Cubic.row_inj o.order u).injOn (s := (range g : Set ℕ))
  rw [centerMass_eq_of_sum_1 _ _ hs,sum_image hi] at hc
  rw [sum_image hi] at hs
  refine ⟨fun i => q (Cubic.row k u i),le_rfl,hl,hr,hm,
    fun _ hj => hq _ (mem_image_of_mem _ (mem_range.mpr hj)),?_⟩
  intro j hj
  induction j with
  | zero => simpa [fall,hyper] using hs
  | succ j ih =>
    have he := congrFun hc (⟨j,hj⟩ : Fin k)
    rw [Finset.sum_apply] at he
    simp only [id_eq,Pi.smul_apply,Cubic.row,Pi.sub_apply,sample,smul_eq_mul,error,
      mul_sub,sum_sub_distrib] at he
    have hh := ih (by omega)
    simp only [zero_mul,add_zero] at hh ⊢
    simp only [fall_step]
    rw [← hh,Finset.mul_sum] at he
    have ht : ∑ i ∈ range g, q (Cubic.row k u i)*(u*fall j (i+1)) =
        ∑ i ∈ range g, u*(q (Cubic.row k u i)*fall j (i+1)) :=
      sum_congr rfl fun _ _ => by ring
    unfold Cubic.row at ht ⊢
    rw [ht] at he
    exact sub_left_injective he

def scaled (x p : ℝ) (j : ℕ) := ∏ i ∈ range j, (x-i*p)
abbrev Data := Fin 4 → ℝ

def point (u : ℝ) : Data := ![0,u,u,u]
def model (x : Data) (j : ℕ) :=
  scaled (x 2) (x 0) j * scaled (x 3) (x 0) j / scaled (x 1) (x 0 ^ 2) j

lemma scaled_zero (x j) : scaled x 0 j = x^j := by simp [scaled]

lemma scaled_nat (n : ℕ) (p : ℝ) (j) : scaled (n*p) p j = fall j n * p^j := by
  induction j with
  | zero => simp [scaled,fall]
  | succ j ih =>
    rw [scaled,prod_range_succ,← scaled,ih,fall_succ,pow_succ]
    ring

lemma model_point (hu : 0 < u) (j) : model (point u) j = u^j := by
  simp [model,point,scaled_zero,mul_div_cancel_right₀ _ (pow_pos hu j).ne']

lemma model_nat {p : ℝ} (hp : 0 < p) (m l r : ℕ) :
    model ![p,m*p^2,l*p,r*p] = hyper m l r := by
  ext j
  change scaled (l*p) p j * scaled (r*p) p j / scaled (m*p^2) (p^2) j = _
  rw [scaled_nat,scaled_nat,scaled_nat,hyper]
  have he : (p^2)^j = p^j*p^j := by rw [← pow_add,← pow_mul,two_mul]
  rw [he,mul_mul_mul_comm,mul_div_mul_right _ _ (by positivity)]

lemma model_cont (hu : 0 < u) (j) : ContinuousAt (fun x => model x j) (point u) := by
  apply ContinuousAt.div
  · unfold scaled
    fun_prop
  · unfold scaled
    fun_prop
  · change scaled u ((0:ℝ)^2) j ≠ 0
    rw [zero_pow (by decide : (2:ℕ) ≠ 0),scaled_zero]
    exact (pow_pos hu _).ne'

lemma error_cont (k : ℕ) (hu : 0 < u) :
    Tendsto (fun x => error k u (model x)) (𝓝 (point u)) (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro j
  have ht := (model_cont hu (j.val+1)).tendsto.sub
    ((model_cont hu j.val).tendsto.const_mul u)
  rw [model_point hu,model_point hu,pow_succ',sub_self] at ht
  exact ht

def Stable (k g : ℕ) (u a z : ℝ) :=
  ∀ (m l r : ℕ) (p : ℝ), 0 < p → p < a → |m*p^2-u| < a →
    |l*p-u| < a → |r*p-u| < a → ∃ q, Counts k g m l r z q

lemma local_models {g : ℕ} (H : ℕ → ℕ → ℕ → Prop) (hu : 0 < u) (B : (ℕ → ℝ) → Prop)
    (room : ∀ᶠ x in 𝓝 (point u), B (model x))
    (liftB : ∀ m l r : ℕ, g ≤ l → g ≤ r → l+r ≤ m → B (hyper m l r) →
      H m l r) : ∃ a : ℝ, 0 < a ∧ ∀ (m l r : ℕ) (p : ℝ), 0 < p → p < a →
      |m*p^2-u| < a → |l*p-u| < a → |r*p-u| < a → H m l r := by
  have hc : ∀ i, Tendsto (fun x : Data => x i) (𝓝 (point u)) (𝓝 (point u i)) :=
    fun _ => (continuous_apply _).continuousAt
  have h₁ := ((hc 0).const_mul (g:ℝ)).eventually_lt (hc 2) (by simpa [point] using hu)
  have h₂ := ((hc 0).const_mul (g:ℝ)).eventually_lt (hc 3) (by simpa [point] using hu)
  have h₃ := (((hc 2).add (hc 3)).mul (hc 0)).eventually_lt (hc 1)
    (by simpa [point] using hu)
  have h₄ := room
  obtain ⟨a,ha,hh⟩ := Metric.mem_nhds_iff.mp (h₁.and (h₂.and (h₃.and h₄)))
  refine ⟨a,ha,?_⟩
  intro m l r p hp hp' hm hl hr
  let x : Data := ![p,m*p^2,l*p,r*p]
  have hx : x ∈ Metric.ball (point u) a := by
    rw [Metric.mem_ball,dist_pi_lt_iff ha]
    intro i
    fin_cases i <;> simp [x,point,Real.dist_eq,abs_of_pos hp,hp',hm,hl,hr]
  obtain ⟨hl',hr',hm',hc'⟩ := hh hx
  change (g:ℝ)*p < l*p at hl'
  change (g:ℝ)*p < r*p at hr'
  change (l*p+r*p)*p < m*p^2 at hm'
  change B (model x) at hc'
  unfold x at hc'
  rw [model_nat hp] at hc'
  refine liftB m l r ?_ ?_ ?_ hc'
  · exact_mod_cast (lt_of_mul_lt_mul_right hl' hp.le).le
  · exact_mod_cast (lt_of_mul_lt_mul_right hr' hp.le).le
  · rw [← add_mul,mul_assoc,← sq] at hm'
    exact_mod_cast (lt_of_mul_lt_mul_right hm' (sq_nonneg _)).le

lemma locally_stable {z : ℝ} (hu : 0 < u) (B : (ℕ → ℝ) → Prop)
    (room : ∀ᶠ x in 𝓝 (point u), B (model x))
    (liftB : ∀ m l r : ℕ, g ≤ l → g ≤ r → l+r ≤ m → B (hyper m l r) →
      ∃ q, Counts k g m l r z q) : ∃ a : ℝ, 0 < a ∧ Stable k g u a z :=
  local_models (fun m l r => ∃ q, Counts k g m l r z q) hu B room liftB

lemma OpenLaw.stable (o : OpenLaw k g u) : ∃ a : ℝ, 0 < a ∧ Stable k g u a 0 :=
  locally_stable o.pos (fun f => error k u f ∈ body k g u)
    ((error_cont k o.pos).eventually o.room) (fun _ _ _ => o.transfer)

end Erdos749.Moment.Exposure
