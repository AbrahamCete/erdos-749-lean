import Erdos749.ExposureMask
import Erdos749.ExposureOpen

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Exposure

/-! The activation rate p is a small *constant*, chosen after the
tolerable relative error. All three applications of concentration
therefore use a single finite threshold independent of the target. -/

variable {k g : ℕ} {u Z : ℝ}

def Concentration (d : ℕ) (e B : ℝ) :=
  ∀ (b : Coin) (S : Bits), B ≤ mass b S →
    ∃ v : Draw Bits, v.On (fun F => F ⊆ S ∧ near e (mass b S) F) ∧ matchD d b S v

def Flexible (k g : ℕ) (u a z : ℝ) :=
  ∀ (m l r : ℕ) (p : ℝ), 0 < p → p < a → |m*p^2-u| < a →
    |l*p-u| < a → |r*p-u| < a → ∃ z' ≤ z, ∃ q, Counts k g m l r z' q

structure Params (k g : ℕ) (u Z : ℝ) where
  a : ℝ
  e : ℝ
  p : ℝ
  B : ℝ
  a0 : 0 < a
  au : a ≤ u
  stable : Flexible k g u a Z
  e0 : 0 < e
  eu : e*(2*u) ≤ a/8
  p0 : 0 < p
  pa : p < a
  p1 : p ≤ 1/2
  B1 : 1 ≤ B
  Bp : B*p ≤ u/2
  law : Concentration (2*k+1) e B

theorem flexible_parameters (hx : 0 < u) (ho : ∃ a : ℝ, 0 < a ∧ Flexible k g u a Z) : Nonempty (Params k g u Z) := by
  obtain ⟨c,hc,hs⟩ := ho
  let a := min c u
  have ha : 0 < a := lt_min hc hx
  have hu : a ≤ u := min_le_right _ _
  have hh : a ≤ c := min_le_left _ _
  let e := a/(16*u)
  have he : Width e := by
    refine ⟨by unfold e; positivity,?_⟩
    rw [show e = a/(16*u) by rfl,div_le_one (by positivity)]
    linarith
  obtain ⟨B,hB,h⟩ := concentrate (d := 2*k+1) (by omega) he
  have hb : 0 < B := by linarith
  let p := min (a/2) (min (1/2) (u/2/B))
  have hp : p ≤ a/2 := min_le_left _ _
  refine ⟨⟨a,e,p,B,ha,hu,?_,he.pos,?_,by unfold p; positivity,by linarith,
    (min_le_right _ _).trans (min_le_left _ _),hB,?_,h⟩⟩
  · intro m l r p h₀ h₁ h₂ h₃ h₄
    exact hs m l r p h₀ (h₁.trans_le hh) (h₂.trans_le hh) (h₃.trans_le hh) (h₄.trans_le hh)
  · unfold e
    field_simp
    linarith
  · rw [mul_comm]
    exact (le_div_iff₀ hb).mp ((min_le_right _ _).trans (min_le_right _ _))

theorem parameters (hx : 0 < u) (ho : ∃ a : ℝ, 0 < a ∧ Stable k g u a Z) : Nonempty (Params k g u Z) := by
  obtain ⟨c,hc,hs⟩ := ho
  exact flexible_parameters hx ⟨c,hc,fun m l r p h₀ h₁ h₂ h₃ h₄ =>
    ⟨Z,le_rfl,hs m l r p h₀ h₁ h₂ h₃ h₄⟩⟩

namespace Params

variable (z : Params k g u Z) {m : ℝ} {S : Bits}
include z

lemma upos : 0 < u := z.a0.trans_le z.au

lemma enough (hm : |m-u| < z.a/2) : z.B ≤ m/z.p^2 := by
  have hp := z.p0
  have hb : 0 < z.B := by linarith only [z.B1]
  rw [le_div_iff₀ (by positivity)]
  have he : z.p^2 ≤ z.p := by nlinarith only [hp,z.p1]
  linarith only [mul_le_mul_of_nonneg_left he hb.le,z.Bp,(abs_lt.mp hm).1,z.au]

lemma middle (x : ℝ) (hx : 0 < x) (hm : |m-u| < z.a/2)
    (hh : near z.e (m/x) S) :
    |(S.card:ℝ)*x-m| ≤ z.a/8 := by
  have hs : m ≤ 2*u := by linarith only [(abs_lt.mp hm).2,z.au,z.upos]
  have hr := mul_le_mul_of_nonneg_right hh hx.le
  rw [← abs_of_pos hx] at hr
  rw [← abs_mul,abs_of_pos hx,sub_mul,div_mul_cancel₀ _ hx.ne',mul_assoc,div_mul_cancel₀ _ hx.ne'] at hr
  exact hr.trans ((mul_le_mul_of_nonneg_left hs z.e0.le).trans z.eu)

lemma right {M : Bits} (hm : |(M.card:ℝ)*z.p^2-u| < z.a/2)
    (hr : near z.e (M.card*z.p) S) :
    |(S.card:ℝ)*z.p-u| < z.a := by
  have hp := z.p0
  have hh : (M.card:ℝ)*z.p^2/z.p = M.card*z.p := by field_simp
  rw [← hh] at hr
  have he := z.middle _ hp hm hr
  rw [abs_le] at he
  rw [abs_lt] at hm ⊢
  constructor <;> linarith only [he.1,he.2,hm.1,hm.2,z.a0]

end Params

theorem Params.draw (z : Params k g u Z) {a b : ℕ → ℝ} (S : Bits)
    (h : Blend a b z.p) (hm : |(∑ i ∈ S, a i*b i)-u| < z.a/4) :
    ∃ d, Exact g k Z a b S d := by
  let m := ∑ i ∈ S, a i * b i
  have he : mass h.toss S = m/z.p^2 := by rw [mass,Finset.sum_div]; rfl
  have hm' : |m-u| < z.a/2 := by
    change |m-u| < z.a/4 at hm
    linarith only [hm,z.a0]
  have hb : z.B ≤ mass h.toss S := by rw [he]; exact z.enough hm'
  obtain ⟨w,hw,hh⟩ := z.law h.toss S hb
  refine mask h hw hh ?_
  intro T _ ht
  change near z.e (mass h.toss S) T at ht
  rw [he] at ht
  have hx := z.middle _ (sq_pos_of_pos z.p0) hm' ht
  change |m-u| < z.a/4 at hm
  have hu : |(T.card:ℝ)*z.p^2-u| < z.a/2 := by
    rw [abs_lt] at hm ⊢
    rw [abs_le] at hx
    constructor <;> linarith only [hx.1,hx.2,hm.1,hm.2,z.a0]
  have hp := z.p0
  have hy : z.B ≤ (T.card:ℝ)*z.p := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [z.Bp,(abs_lt.mp hu).1,z.au]
  have hz : z.p ∈ Set.Icc (0:ℝ) 1 := ⟨hp.le,by linarith only [z.p1]⟩
  rw [← flat_mass _ hz] at hy
  obtain ⟨v,hv,hv'⟩ := z.law _ _ hy
  rw [flat_mass] at hv
  refine inner T hz v hv hv' fun F G hf hg => z.stable _ _ _ _ hp z.pa ?_
    (z.right hu hf) (z.right hu hg)
  linarith only [hu,z.a0]

end Erdos749.Moment.Exposure
