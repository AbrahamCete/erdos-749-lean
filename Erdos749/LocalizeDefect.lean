import Erdos749.LocalizeTarget

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Localize

/-! A finite-population error estimate for the marked law. No
eventual-in-n threshold is used: it is uniform in the profile. -/

open Cubic Marked

variable {a : Coin} {n : ℕ} {S : V} {δ : ℝ}

lemma Fits.q (ha : Fits a δ) (n i : ℕ) : a.prob n i ≤ δ^4 := by
  rw [show (4:ℕ) = 2+2 by decide,pow_add]
  exact mul_le_mul (ha.tiny i) (ha.tiny _) (a.pos _) (sq_nonneg _)

lemma soft_step {u d x y b c : ℝ} {k : ℕ} (h0 : 0 ≤ u) (h2 : u ≤ 2)
    (hd : 0 ≤ d) (hb : 0 ≤ b) (hu : u^k ≤ c)
    (hx : u^k - b*d ≤ x ∧ x ≤ u^k)
    (hy : (u - k*d)*x ≤ y ∧ y ≤ u*x) :
    u^(k+1) - (2*b+k*c)*d ≤ y ∧ y ≤ u^(k+1) := by
  rw [pow_succ]
  constructor
  · linarith only [hy.1,mul_le_mul_of_nonneg_left hx.1 h0,
      mul_le_mul_of_nonneg_right h2 (mul_nonneg hb hd),
      mul_le_mul_of_nonneg_left (hx.2.trans hu) (mul_nonneg (Nat.cast_nonneg k) hd)]
  · linarith only [hy.2,mul_le_mul_of_nonneg_left hx.2 h0]

lemma Fits.population (ha : Fits a δ) (n : ℕ) :
    let u := a.total n
    ∀ j ≤ 4, limitE u j - 2*δ^4 ≤ elem (a.prob n) (slots n) j ∧
      elem (a.prob n) (slots n) j ≤ limitE u j := by
  have hh (j) : (a.total n - j*δ^4) * Cubic.moment a j n ≤ Cubic.moment a (j+1) n ∧
      Cubic.moment a (j+1) n ≤ a.total n * Cubic.moment a j n :=
    a.fac_sandwich (subset_refl _) j (fun i _ => ha.q n i)
  have h0 := Marked.total_pos a n
  have h2 := ha.mass n
  have hu (j : ℕ) : a.total n ^ j ≤ 2 ^ j := pow_le_pow_left₀ h0 h2 _
  have hx1 : a.total n ^ 1 - 0*δ^4 ≤ Cubic.moment a 1 n ∧
      Cubic.moment a 1 n ≤ a.total n ^ 1 := by simp [moment_one]
  have hx2 := soft_step h0 h2 (by positivity) (by norm_num)
    (hu 1) hx1 (hh 1)
  have hx3 := soft_step h0 h2 (by positivity) (by norm_num) (hu 2) hx2 (hh 2)
  have hx4 := soft_step h0 h2 (by positivity) (by norm_num) (hu 3) hx3 (hh 3)
  have hx0 := moment_zero a n
  intro u j hj
  unfold u
  simp only [elem_eq] at hx0 hx1 hx2 hx3 hx4
  norm_num [Nat.factorial] at hx0 hx1 hx2 hx3 hx4
  interval_cases j <;> norm_num [limitE,Nat.factorial] <;> constructor <;>
    linarith only [hx0,hx1,hx2,hx3,hx4,sq_nonneg (δ^2)]

lemma Fits.erased (ha : Fits a δ) (n : ℕ) (hc : S.card ≤ 4) :
    ∀ j ≤ 4, limitE (a.total n) j - 10*δ^4 ≤ elem (a.prob n) (slots n \ S) j ∧
      elem (a.prob n) (slots n \ S) j ≤ limitE (a.total n) j := by
  intro j hj
  have he := ha.population n j hj
  refine ⟨?_,(elem_mono (a.prob_pos n) sdiff_subset j).trans he.2⟩
  cases j with
  | zero =>
    simp [elem,limitE]
    linarith only [sq_nonneg (δ^2)]
  | succ j =>
    have hh := erase_many (a.prob_pos n) (slots n) S j
    have hu : ∑ i ∈ S, a.prob n i ≤ 4*δ^4 := by
      refine (sum_le_card_nsmul _ _ _ (fun i _ => ha.q n i)).trans ?_
      rw [nsmul_eq_mul]
      gcongr
      exact_mod_cast hc
    have hc' : limitE (a.total n) j ≤ 2 := by
      apply le_trans (b := limitE 2 j)
      · unfold limitE
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (Marked.total_pos _ _) (ha.mass _) _) (by positivity)
      · have : j ≤ 3 := by omega
        interval_cases j <;> norm_num [limitE,Nat.factorial]
    have hb := mul_le_mul hu ((ha.population n j (by omega)).2.trans hc')
      (elem_pos (a.prob_pos n) _ _) (by positivity)
    linarith only [he.1,hh,hb]


lemma Fits.defect (ha : Fits a δ) (n : ℕ) (hc : S.card ≤ 4) (k) :
    |Marked.coeff (a.prob n) factor (slots n \ S) k - Octa.limit (a.total n) k| ≤
      60*δ^4 := by
  rw [Marked.coeff,Octa.limit,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (10*δ^4) ?_).trans ?_)
  · intro j _
    rw [← mul_sub,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    by_cases hj : j ≤ 4
    · obtain ⟨hl,hu⟩ := ha.erased n hc j hj
      have hh : |factor (j+k)| ≤ 1 := by unfold factor; split_ifs <;> norm_num
      refine (mul_le_of_le_one_left (abs_nonneg _) hh).trans (abs_le.mpr ⟨?_,?_⟩)
      · linarith only [hl]
      · linarith only [hu,sq_nonneg (δ^2)]
    · rw [factor_top _ (by omega),abs_zero,zero_mul]
      positivity
  · rw [nsmul_eq_mul,card_range]
    norm_num
    linarith

lemma slack {u : ℝ} (hp : 0 < δ) (hd : δ ≤ 1/512) (hu : u ≤ 2-64*δ)
    {k : ℕ} (hk : k ≤ 4) : 60*δ^4 ≤ Octa.limit u k := by
  have ht : 64*δ ≤ 2-u := by linarith
  have hs : δ ≤ 1 := by linarith
  have he := pow_le_of_le_one hp.le hs (by decide : (4:ℕ) ≠ 0)
  have he' := pow_le_pow_of_le_one hp.le hs (by decide : (2:ℕ) ≤ 4)
  have hz : 0 ≤ 2-u := by linarith
  interval_cases k
  · rw [limit_zero]
    nlinarith only [mul_le_mul_of_nonneg_left hd hp.le,he',sq_nonneg ((2-u)^2),ht,hp]
  · have hh : Octa.limit u 1 = 1/3 + (2-u)^3/12 := by
      norm_num [Octa.limit,limitE,Finset.sum_range_succ,factor,Nat.factorial]
      ring
    rw [hh]
    linarith only [he,hd,pow_nonneg hz 3]
  · have hh : Octa.limit u 2 = (2-u)^2/4 := by
      norm_num [Octa.limit,limitE,Finset.sum_range_succ,factor,Nat.factorial]
      ring
    rw [hh]
    linarith only [he',sq_nonneg δ,pow_le_pow_left₀ (by positivity) ht 2]
  · have hh : Octa.limit u 3 = (2-u)/2 := by
      norm_num [Octa.limit,limitE,Finset.sum_range_succ,factor,Nat.factorial]
      ring
    rw [hh]
    linarith only [ht,he',mul_le_mul_of_nonneg_left hd hp.le,hp]
  · norm_num [Octa.limit,limitE,Finset.sum_range_succ,factor,Nat.factorial]
    linarith only [he,hd]


def atomic (a : Coin) (n) :=
  Marked.invert (slots n) (Marked.entry (a.prob n) factor)

lemma atomic_top (a : Coin) (n) (S : V) (hs : 4 < S.card) : atomic a n S = 0 := by
  rw [atomic,invert]
  refine sum_eq_zero fun T ht => ?_
  have h := hs.trans_le (card_le_card (mem_filter.mp ht).2)
  simp [entry,factor_top _ h]

lemma Fits.weight (ha : Fits a δ) (hS : S ⊆ slots n) : 0 ≤ atomic a n S := by
  by_cases hc : 4 < S.card
  · rw [atomic_top a n S hc]
  have hh := Nat.le_of_not_gt hc
  rw [atomic,invert_coeff _ _ hS (fun j hj => factor_top j (by omega))]
  refine mul_nonneg (prod_nonneg fun _ _ => a.prob_pos _ _) ?_
  linarith only [slack ha.pos ha.small (ha.total n) hh,
    (abs_le.mp (ha.defect n hh S.card)).1]

lemma Fits.mask (ha : Fits a δ) (n) :
    ∃ v, Mask a n v ∧ v.E vacant = atomic a n ∅ := by
  let T := (slots n).powerset
  have hw (X) (hx : X ∈ T) := ha.weight (mem_powerset.mp hx)
  have he : ∑ X ∈ T, atomic a n X = 1 := by
    have hh := Marked.marginal (empty_subset (slots n)) (Marked.entry (a.prob n) factor)
    simpa [atomic,Marked.test,Marked.entry,factor,T] using hh
  refine ⟨Exposure.Draw.weighted T _ hw he,⟨?_,fun _ hh => Marked.marginal hh _⟩,?_⟩
  · intro f hf
    rw [Exposure.Draw.weighted_E]
    refine sum_nonneg fun X hx => ?_
    by_cases hc : X.card ≤ 4
    · exact mul_nonneg (hw _ hx) (hf X ⟨mem_powerset.mp hx,hc⟩)
    · rw [atomic_top a n X (lt_of_not_ge hc),zero_mul]
  · rw [Exposure.Draw.weighted_E]
    simp [vacant,T,mul_ite]

lemma Fits.loss (ha : Fits a δ) (hn : 2-128*δ ≤ a.total n) :
    atomic a n ∅ ≤ 165*δ := by
  have he : atomic a n ∅ = Marked.coeff (a.prob n) factor (slots n) 0 := by
    rw [atomic,invert_coeff _ _ (empty_subset _) (fun j hj => factor_top j (by omega))]
    simp
  have hh := (abs_le.mp (ha.defect (S := ∅) n (by simp) 0)).2
  rw [sdiff_empty,limit_zero] at hh
  have hx : 0 ≤ 2-a.total n := sub_nonneg.mpr (ha.mass n)
  have hy : 2-a.total n ≤ 1 := by linarith only [hn,ha.small]
  rw [he]
  linarith only [hh,hn,ha.pos,pow_le_of_le_one hx hy (by decide : (4:ℕ) ≠ 0),
    pow_le_of_le_one ha.pos.le (show δ ≤ 1 by linarith [ha.small]) (by decide : (4:ℕ) ≠ 0)]

end Erdos749.Moment.Localize
