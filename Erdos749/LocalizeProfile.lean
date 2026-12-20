import Erdos749.LocalizeSmooth
import Erdos749.LocalizeDefect

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Localize

/-! A quantitative family satisfying the Gram, localizing and marked
conditions simultaneously. The same profile works at every horizon. -/

open Cubic
variable {a : Coin} {δ : ℝ} {K : ℕ}

lemma Fits.priced (ha : Fits a δ) (hp : ∀ i, a.p i ≤ 4*central i) (N) :
    Priced a (range N) := by
  have hd := ha.small
  have h0 := ha.pos
  have ht : δ^2 ≤ δ/2 := by nlinarith
  have hf : ∑ i ∈ range N, a.p i ^ 4 ≤ 128*δ^2 := by
    calc
      _ ≤ ∑ i ∈ range N, 128*δ^2*(central i - central (i+1)) := by
        refine sum_le_sum fun i _ => ?_
        have hc := pow_le_pow_left₀ (a.pos _) (hp i) 3
        rw [pow_succ']
        refine (mul_le_mul (ha.tiny _) hc (pow_nonneg (a.pos _) _) (sq_nonneg _)).trans ?_
        linarith only [mul_le_mul_of_nonneg_left (Octa.cubic i) (sq_nonneg δ)]
      _ ≤ _ := by
        rw [← Finset.mul_sum,sum_range_sub',central]
        exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (central_pos _).le)
  apply Octa.priced (fun i => (ha.tiny i).trans ht) ha.total (by linarith)
  have he := price_arith (by linarith : 0 ≤ 2-64*δ) (by linarith) (σ := δ/2) (by ring)
  nlinarith only [he,hf,mul_le_mul_of_nonneg_left hd h0.le,h0]

lemma Fits.near (ha : Fits a δ) {n : ℕ} (he : (a.p ⋆₀ a.p) n = 2*(2-64*δ)) :
    2-128*δ ≤ a.total n := by
  have hd := ha.small
  have h0 := ha.pos
  rw [Marked.split_sum] at he
  have hm : midProb a n ^ 2 ≤ δ := by
    unfold midProb
    split
    · have hh : a.p (n/2) ≤ δ := (ha.tiny _).trans (by nlinarith)
      nlinarith [a.pos (n/2)]
    · simpa using h0.le
  linarith

theorem smoothed (hδ : 0 < δ) (hd : δ ≤ 1/512) (hk : 16 ≤ K * δ^4) :
    ∃ a : Coin, Fits a δ ∧ (∀ i, a.p i ≤ 4*central i) ∧
      ∀ n ≥ 2*K, 2-128*δ ≤ a.total n := by
  have hK : 0 < K := Nat.pos_of_ne_zero (fun he => by norm_num [he] at hk)
  let u := 2-64*δ
  have hu : 0 ≤ u := by unfold u; linarith
  have hr : √(2*u) ≤ 2 := (sqrt_le_iff).mpr ⟨by norm_num,by unfold u; linarith⟩
  let p : Seq := √(2*u) • smooth K
  have hp (i) : p i = √(2*u)*smooth K i := rfl
  have hx (i) : 0 ≤ p i := mul_nonneg (sqrt_nonneg _) (smooth_nonneg _ _)
  have hy (i) : p i ≤ δ^2 := by
    have hh := smooth_square hK i
    have hh' : (2*smooth K i)^2 ≤ (δ^2)^2 := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < K by positivity)
      linarith only [hh,hk]
    rw [hp]
    exact (mul_le_mul_of_nonneg_right hr (smooth_nonneg _ _)).trans
      (le_of_sq_le_sq hh' (sq_nonneg _))
  let a := (⟨p,hx,fun i => (hy i).trans (by nlinarith)⟩ : Coin)
  have hc (n) : (a.p ⋆₀ a.p) n = 2*u*(box K ⋆₀ (box K ⋆₀ fun _ => 1)) n := by
    change ((√(2*u) • smooth K) ⋆₀ (√(2*u) • smooth K)) n = _
    rw [conv_scale,conv_comm,conv_scale,flat,smul_smul,← sq,sq_sqrt (by positivity)]
    rfl
  have ha : Fits a δ := by
    refine ⟨hδ,hd,hy,fun n => ?_⟩
    have ht := hc n
    rw [Marked.split_sum] at ht
    have hh := average hK (box K ⋆₀ fun _ => 1) n
      (fun i => average hK (fun _ => 1) i fun _ => le_rfl)
    change a.total n ≤ u
    linarith only [ht,sq_nonneg (midProb a n),mul_le_mul_of_nonneg_left hh hu]
  refine ⟨a,ha,fun i => ?_,fun n hn => ha.near ?_⟩
  · have hb := (smooth_bound hK i).trans (mul_le_mul_of_nonneg_left
      (central_anti (show i ≤ i+1 by omega)) (by norm_num))
    change p i ≤ _
    rw [hp]
    linarith only [hb,mul_le_mul_of_nonneg_right hr (smooth_nonneg K i)]
  · rw [hc,saturated (m := K) hK _ (fun j hj =>
      saturated (m := 0) hK _ (fun _ _ => rfl) (by omega)) (by omega),mul_one]

end Erdos749.Moment.Localize
