import Erdos749.ExposureTrim

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Exposure

/-! A certificate may include *every* upper cap, even at targets
outside [0,N). There is no bound on its signed coefficients. -/

variable {a : Coin} {n N c d : ℕ} {e : ℕ → ℝ} {z : ℝ}

def Polynomial (d N : ℕ) (f : Bits → ℝ) :=
  ∃ w : Bits → ℝ, ∀ F ⊆ range N,
    f F = ∑ U ∈ (range N).powerset with U.card ≤ d, w U * query U F

lemma Polynomial.read (f : Bits → ℝ) (hf : Polynomial d N f)
    {v : Draw Bits} (hv : v.On (· ⊆ range N)) (hm : matchD d a (range N) v) :
    v.E f = a.E (range N) f := by
  obtain ⟨w,hw⟩ := hf
  rw [← Draw.coin_E,hv.congr hw,(Draw.on_coin a (range N)).congr hw,Draw.sum_E,Draw.sum_E]
  refine sum_congr rfl fun U hu => ?_
  obtain ⟨h,hc⟩ := mem_filter.mp hu
  rw [Draw.scale,Draw.scale,hm _ (mem_powerset.mp h) hc,coin_match d a (range N)
    _ (mem_powerset.mp h) hc]

def Minorant (d c N n : ℕ) (f : Bits → ℝ) :=
  Polynomial d N f ∧ ∀ F, Budget c n N F → f F ≤ if n < N then miss n F else 0

lemma Enveloped.read (h : Enveloped d c a e) {f : Bits → ℝ} (hf : Minorant d c N n f) :
    a.E (range N) f ≤ if n < N then e n else 0 := by
  obtain ⟨v,hv,hm,he⟩ := h n N
  rw [← hf.1.read f (hv.weaken fun _ h => h.1) hm]
  split_ifs with hn
  · exact (hv.mono (f := f) (g := miss n) (fun F h => by
      simpa only [ite_eq_left hn] using hf.2 F h)).trans (he hn)
  · rw [← v.const 0]
    exact hv.mono fun F h => by simpa only [ite_eq_right hn] using hf.2 F h

/-- It is enough to sum over [0,2N), since all other sums vanish. -/
lemma Enveloped.choose (h : Enveloped d c a e) {f : ℕ → Bits → ℝ}
    (hf : ∀ n < 2*N, Minorant d c N n (f n)) :
    ∃ F ⊆ range N, ∑ n ∈ range (2*N), f n F ≤ ∑ n ∈ range N, e n := by
  obtain ⟨F,hF,hh⟩ := a.choose (range N) (fun F => ∑ n ∈ range (2*N), f n F)
  refine ⟨F,hF,hh.trans ?_⟩
  rw [Coin.sum]
  refine (sum_le_sum (fun n hn => h.read (hf n (mem_range.mp hn)))).trans ?_
  have he : (range (2*N)).filter (· < N) = range N := by
    ext; simp; omega
  rw [← sum_filter,he]

/-- At cap nine no aggregate of local signed polynomial minorants of
vertex degree ≤ 7 can prove even a fixed positive density of holes.
The witness F in this dual statement is *not* asserted to obey the cap. -/
theorem seven_no_density_certificate {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ f : ℕ → Bits → ℝ, (∀ n < 2*N, Minorant 7 9 N n (f n)) →
      ∃ F ⊆ range N, ∑ n ∈ range (2*N), f n F < ε*N := by
  obtain ⟨a,ha,hh⟩ := soft_nine (half_pos hε)
  obtain ⟨b,e,_,he,hb⟩ := envelope (by decide) ha hh
  filter_upwards [he.cesaro.eventually_lt_const (half_lt_self hε),eventually_gt_atTop 0]
    with N hn hn'
  intro f hf
  obtain ⟨F,hF,h⟩ := hb.choose hf
  rw [← div_eq_inv_mul,div_lt_iff₀ (by positivity)] at hn
  exact ⟨F,hF,h.trans_lt hn⟩

end Erdos749.Moment.Exposure
