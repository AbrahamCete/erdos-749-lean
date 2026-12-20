import Erdos749.SextetSquares
import Erdos749.SextetHarmonic

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Sextet

open Mosaic Quint Localize
variable {P X Y Z D A B U S T F J : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {b c : M} {τ : ℝ}

variable {v y : ℝ} {M H : ℕ}

def thickness (δ : ℝ) (L N : ℕ) := ⌊δ*√N/L⌋₊

lemma broad (hd : 0 < δ) (hl : 0 < (L:ℝ)) (hv : 1 ≤ v) (hy : 1 ≤ y)
    (hN : (2*v*L/δ)^2*y^2 ≤ N) : v*y ≤ thickness δ L N := by
  have hp : 0 < y := by linarith
  have hq : 0 < v := by linarith
  have he : 2*v*L/δ*y ≤ √N := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rwa [mul_pow]
  have hu : 2*v*y ≤ δ*√N/L := by
    rw [le_div_iff₀ hl,mul_comm δ]
    have hh := (div_le_iff₀ hd).mp (show 2*v*L*y/δ ≤ √N by rwa [div_mul_eq_mul_div] at he)
    linarith only [hh]
  unfold thickness
  linarith only [hu,Nat.lt_floor_add_one (δ*√N/L),one_le_mul_of_one_le_of_one_le hv hy]

lemma narrow (hd : 0 < δ) (hl : 0 < (L:ℝ)) (N) :
    (thickness δ L N:ℝ)^2*L^2 ≤ δ^2*N := by
  have hh : (thickness δ L N:ℝ) * L ≤ δ*√N :=
    (le_div_iff₀ hl).mp (Nat.floor_le (by positivity))
  rw [← mul_pow]
  apply (pow_le_pow_left₀ (by positivity) hh 2).trans
  rw [mul_pow,Real.sq_sqrt (by positivity)]

lemma stock_mono (h : Stock a s R δ σ) (hm : m ≤ s) : Stock a m R δ σ := by
  refine ⟨h.toSparse,?_⟩
  apply (mul_le_mul_of_nonneg_left (amt_le R h.size_pos (Nat.mul_le_mul_left 5 hm))
    (by norm_num : (0:ℝ) ≤ 3)).trans
  exact h.room.trans (pow_le_pow_of_le_one (sq_nonneg _) (by nlinarith [h.pos,h.small]) hm)

def span (H : ℕ) := 1 + log ((H:ℝ)+1)
def rate (L : ℕ) := 10000000000 * (1+8*(L:ℝ))

lemma span_ge (H : ℕ) : 1 ≤ span H := le_add_of_nonneg_right (log_nonneg (by simp))
lemma rate_ge (L : ℕ) : 10000000000 ≤ rate L := by
  unfold rate;linarith [Nat.cast_nonneg (α := ℝ) L]

lemma rate_price (H L : ℕ) :
    10000000000*(8*L*log ((H:ℝ)+1)) ≤ rate L * span H := by
  unfold rate span
  nlinarith [log_nonneg (by simp : (1:ℝ) ≤ H+1)]

lemma make_ready (h : Stock a 1 R δ (2/M)) (hr : 22 ≤ R)
    (he : ∑ i ∈ range H, a.p i ^ 2 ≤ 8*L*log ((H:ℝ)+1))
    (ht : 0 < τ) (hs : τ ≤ 1) (hb : 16*τ*(rate L)^24 ≤ δ^2)
    (hm : 2/τ^2*span H^48 ≤ M) :
    Ready a H R δ (2/M) (rate L*span H) (τ/span H^24) := by
  have hh := span_ge H
  have hp : 0 < span H := by linarith
  have hq : 0 < (M:ℝ) := lt_of_lt_of_le (by positivity) hm
  have ht' : τ/span H^24 ≤ 1 :=
    div_le_one_of_le₀ (hs.trans (one_le_pow₀ hh)) (by positivity)
  have he' : 2/M ≤ (τ/span H^24)^2 := by
    rw [div_pow,← pow_mul,show 24*2=(48:ℕ) by decide]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hm
    rw [div_le_div_iff₀ hq (by positivity)]
    linarith only [hm]
  refine ⟨⟨h.size_pos,he'.trans (pow_le_one₀ (by positivity) ht'),h.pointwise,?_,?_⟩,h,
    hr,by positivity,ht',he',?_⟩
  · exact (rate_ge _).trans (le_mul_of_one_le_right
      (show 0 ≤ rate L by linarith [rate_ge L]) hh)
  · exact (mul_le_mul_of_nonneg_left he (by norm_num)).trans (rate_price _ _)
  rw [mul_pow]
  apply le_trans _ hb
  field_simp
  exact le_rfl

end Erdos749.Moment.Sextet
