import Erdos749.CubicConv
import Mathlib.Analysis.Fourier.ZMod

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Cubic
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Marked

/-! A finite, non-wrapping Parseval inequality. Comparing two squared
polynomials costs the coefficient L² norm of their difference, rather
than the L¹ norm. No regularity is assumed of the coefficient vectors. -/

open AddChar ZMod
open scoped ComplexConjugate

def en (L : ℕ) (f : Seq) : ℝ := ∑ i ∈ range L, (f i)^2

lemma en_nonneg (L : ℕ) (f : Seq) : 0 ≤ en L f :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma cauchy {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ S, f i)^2 ≤ (S.card:ℝ) * ∑ i ∈ S, (f i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) f

variable {M : ℕ} [NeZero M]

def ev (M : ℕ) [NeZero M] (f : Seq) (w : ZMod M) : ℂ :=
  ∑ i ∈ range M, (f i:ℂ) * stdAddChar ((i:ZMod M)*w)

lemma orth {i j : ℕ} (hi : i < M) (hj : j < M) :
    (∑ w : ZMod M, stdAddChar ((i:ZMod M)*w) * conj (stdAddChar ((j:ZMod M)*w))) =
      if i = j then (M:ℂ) else 0 := by
  simp only [← map_neg_eq_conj,← map_add_eq_mul,← sub_eq_add_neg,← sub_mul]
  split_ifs with h
  · simp [h]
  · have hn : (i:ZMod M) - j ≠ 0 := fun he => h (by
      simpa only [val_natCast_of_lt hi,val_natCast_of_lt hj] using
        congrArg ZMod.val (sub_eq_zero.mp he))
    exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar M hn)

lemma parseval (f : Seq) : ∑ w : ZMod M, ‖ev M f w‖^2 = (M:ℝ)*en M f := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.sq_norm,
    ← Complex.mul_conj,ev,map_sum,map_mul,Complex.conj_ofReal,Finset.sum_mul_sum]
  rw [sum_comm]
  unfold en
  rw [Complex.ofReal_sum,Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  calc
    _ = ∑ j ∈ range M, if i=j then (M:ℂ) * ↑(f i ^ 2) else 0 := by
      refine sum_congr rfl fun j hj => ?_
      calc
        _ = (f i:ℂ) * f j * ∑ w : ZMod M,
              stdAddChar ((i:ZMod M)*w) * conj (stdAddChar ((j:ZMod M)*w)) := by
            rw [Finset.mul_sum]
            exact sum_congr rfl fun _ _ => by ring
        _ = _ := by
            rw [orth (mem_range.mp hi) (mem_range.mp hj)]
            split_ifs with h
            · subst j
              push_cast
              ring
            · ring
    _ = _ := by rw [sum_ite_eq,ite_eq_left hi]

def Cuts (L : ℕ) (f : Seq) : Prop := ∀ i ≥ L, f i = 0

lemma fibre (L : ℕ) (f : Seq) (hf : Cuts L f) (n : ℕ) :
    (f ⋆₀ f) n = ∑ p ∈ (range L ×ˢ range L) with p.1 + p.2 = n, f p.1*f p.2 := by
  symm
  refine sum_subset (fun p hp => mem_antidiagonal.mpr (mem_filter.mp hp).2) ?_
  intro p hpn hp
  simp only [mem_filter,mem_product,mem_range,mem_antidiagonal.mp hpn,and_true] at hp
  by_cases h : p.1 < L
  · rw [hf _ (le_of_not_gt fun h' => hp ⟨h,h'⟩),mul_zero]
  · rw [hf _ (le_of_not_gt h),zero_mul]

lemma ev_sq {L : ℕ} (h : 2*L ≤ M) (f : Seq) (hf : Cuts L f) (w : ZMod M) :
    ev M (f ⋆₀ f) w = (ev M f w)^2 := by
  have he : ev M f w = ∑ i ∈ range L, (f i:ℂ)*stdAddChar ((i:ZMod M)*w) := by
    symm
    refine sum_subset (range_mono (by omega)) fun i _ hi => ?_
    simp [hf i (le_of_not_gt fun a => hi (mem_range.mpr a))]
  have hh : ∀ p ∈ range L ×ˢ range L, p.1 + p.2 ∈ range M := by
    simp only [mem_product,mem_range]
    omega
  rw [he,sq,Finset.sum_mul_sum,← sum_product',
    ← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1+p.2) hh]
  refine sum_congr rfl fun n _ => ?_
  rw [fibre L f hf,Complex.ofReal_sum,Finset.sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [← (mem_filter.mp hp).2,Nat.cast_add,add_mul,map_add_eq_mul,Complex.ofReal_mul]
  ring

lemma compare {L : ℕ} (h : 2*L ≤ M) (f g : Seq) (hf : Cuts L f) (hg : Cuts L g) :
    en M f ≤ en M g + √(en M ((f ⋆₀ f) - (g ⋆₀ g))) := by
  let d := (f ⋆₀ f) - (g ⋆₀ g)
  have he (w : ZMod M) : ev M d w = (ev M f w)^2 - (ev M g w)^2 := by
    rw [← ev_sq h f hf,← ev_sq h g hg]
    simp only [ev,d,Pi.sub_apply,Complex.ofReal_sub,sub_mul,sum_sub_distrib]
  have hc := cauchy univ fun w : ZMod M => ‖ev M d w‖
  rw [card_univ,ZMod.card,parseval] at hc
  have hh : ∑ w : ZMod M, ‖ev M d w‖ ≤ (M:ℝ) * √(en M d) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (en_nonneg _ _)]
    nlinarith only [hc]
  have hm : (0:ℝ) < M := by exact_mod_cast NeZero.pos M
  apply le_of_mul_le_mul_left _ hm
  rw [mul_add,← parseval,← parseval]
  refine le_trans ?_ (add_le_add_right hh _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  have hw := norm_sub_norm_le ((ev M f w)^2) ((ev M g w)^2)
  rw [norm_pow,norm_pow,← he w] at hw
  linarith only [hw]

end Erdos749.Moment.Marked
