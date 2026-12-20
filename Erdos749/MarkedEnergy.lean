import Erdos749.MarkedWeighted
import Erdos749.MarkedSpec

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Cubic
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Marked

/-! A logarithmic energy bound for any common vertex profile, without
a pointwise envelope. The error for missed strict sums includes the
diagonal; its square, not its first moment, enters Parseval. -/

variable {a : Coin} {H : Seq} {K r : ℝ} {M L h : ℕ}

def budget (H : Seq) (L : ℕ) := ∑ n ∈ range L, H n

lemma budget_mono (hH : ∀ n, 0 ≤ H n) : Monotone (budget H) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => hH _

lemma Spec.first (s : Spec a H K) (hr : 0 ≤ r) (hr' : r ≤ 1) (hm : L ≤ M) :
    let f := taper r L a.p
    let g := taper r L refSeq
    en L ((f ⋆₀ f) - (g ⋆₀ g)) ≤ (en M f)^2/16 + 260*(budget H L + en M f) := by
  dsimp only
  refine le_trans ?_ (add_le_add (div_le_div_of_nonneg_right (squares_weighted a r hm)
    (by norm_num : (0:ℝ) ≤ 16)) (mul_le_mul_of_nonneg_left
    (add_le_add_right (mid_weighted a hr hr' hm) (budget H L)) (by norm_num : (0:ℝ) ≤ 260)))
  rw [en,budget,Finset.sum_div,← sum_add_distrib,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  rw [Pi.sub_apply,tapered _ _ (mem_range.mp hn),tapered _ _ (mem_range.mp hn),
    ref_conv,← mul_sub,mul_pow]
  have hx : (r^n)^2 ≤ 1 := pow_le_one₀ (pow_nonneg hr _) (pow_le_one₀ hr hr')
  linarith only [mul_le_mul_of_nonneg_left (s.err n) (sq_nonneg (r^n)),
    mul_le_mul_of_nonneg_right hx (s.pos n)]

lemma Spec.energy (s : Spec a H K) (hr : 0 ≤ r) (hr' : r ≤ 1) (he : r^h = 1/2)
    (hL : L = h*h) :
    let f := taper r L a.p
    let g := taper r L refSeq
    en (2*L) ((f ⋆₀ f) - (g ⋆₀ g)) ≤
      (en (2*L) f)^2/16 + 260*(budget H L + en (2*L) f) + K^2 := by
  have ha := s.first hr hr' (show L ≤ 2*L by omega)
  have ht := taper_tail a.pos ref_pos s.cap (fun n => (ref_conv n).le.trans
    ((by norm_num : (4:ℝ) ≤ 10).trans s.size)) hr hr' he hL
  dsimp only
  conv_lhs => rw [en,two_mul,sum_range_add]
  exact add_le_add ha ht

lemma absorb {x y m K : ℝ} (hm : 0 ≤ m) (hk : 10 ≤ K)
    (h : x ≤ 8*(m+1) + √y) (he : y ≤ x^2/16 + 260*(m^2+x) + K^2) :
    x ≤ 2000*K*(m+1) := by
  by_contra! h'
  have h1 : 2000*K ≤ x := by nlinarith only [h',hm,hk]
  have h2 : 20000*(m+1) ≤ x := by nlinarith only [h',hm,hk]
  have h3 : 20000 ≤ x := by linarith only [h2,hm]
  have h4 : √y ≤ x/2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by linarith only [h3],?_⟩
    have hx : 0 ≤ x := by linarith only [h3]
    have hm' : 20000*m ≤ x := by linarith only [h2]
    linarith only [he,pow_le_pow_left₀ (by linarith only [hk]) h1 2,
      pow_le_pow_left₀ (by positivity) hm' 2,mul_le_mul_of_nonneg_right h3 hx,sq_nonneg x]
  linarith only [h4,h,h2,hm]

theorem Spec.log_energy (s : Spec a H K) (m : ℕ)
    (hh : budget H (2^(2*m)) ≤ (m:ℝ)^2) :
    en (2^m) a.p ≤ 8000*K*((m:ℝ)+1) := by
  let h := 2^m
  let L := h*h
  let M := 2*L
  let r := (1/2:ℝ)^((h:ℝ)⁻¹)
  have hp : 0 < h := Nat.two_pow_pos _
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ 1 := rpow_le_one (by norm_num) (by norm_num) (by positivity)
  have he : r^h = 1/2 := Real.rpow_inv_natCast_pow (by norm_num) hp.ne'
  have hL : L = 2^(2*m) := by unfold L h; rw [two_mul,pow_add]
  have hM : M = 2^(2*m+1) := by rw [pow_succ,← hL,mul_comm]
  have hl : h ≤ L := Nat.le_mul_of_pos_left h hp
  have hm : L ≤ M := Nat.le_mul_of_pos_left _ (by decide)
  have : NeZero M := ⟨(hp.trans_le (hl.trans hm)).ne'⟩
  let f := taper r L a.p
  let g := taper r L refSeq
  have hc := compare (show 2*L ≤ M by rfl) f g (cut_taper _ _ _) (cut_taper _ _ _)
  have hg : en M g ≤ 8*((m:ℝ)+1) := by
    refine (upper_energy refSeq hr hr' M L).trans ((ref_en (2*m+1) hM.le).trans ?_)
    push_cast
    linarith
  rw [← hL] at hh
  have hu := absorb (Nat.cast_nonneg (α := ℝ) m) s.size
    (hc.trans (add_le_add_left hg _))
    ((s.energy hr hr' he (show L = h*h by rfl)).trans (by gcongr))
  linarith only [hu,lower_energy a.p hr hr' he hl (hl.trans hm)]

end Erdos749.Moment.Marked
