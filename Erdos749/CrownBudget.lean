import Erdos749.CrownToll

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Crown

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


def increase (a : Coin) (N : ℕ) (b : M) :=
  ∑ X ∈ six N, ∑ Y ∈ six N, b X*b Y*stitch a X Y

lemma capacity_mono (h : Capacity a L σ ρ K Ω) (hle : N ≤ L) :
    Capacity a N σ ρ K Ω := by
  refine ⟨h.pos,h.tiny,h.small,h.large,h.one,h.point,h.conv,?_,?_⟩
  · exact (sum_le_sum_of_subset_of_nonneg (range_mono hle) fun i _ _ =>
      pow_nonneg (a.pos i) 3).trans h.third
  exact (sum_le_sum_of_subset_of_nonneg (range_mono hle) fun i _ _ =>
    sq_nonneg (a.p i)).trans h.second

lemma blanket_nn (a : Coin) (N : ℕ) (b : M) : 0 ≤ blanket a N b := by
  rw [rank_sum]
  exact sum_nonneg fun I _ => mul_nonneg (wt_pos a I) (sq_nonneg _)

lemma refund (h : Capacity a (2*N+1) σ ρ K Ω) (b : M) :
    blanket a N b ≤ increase a N b + 10^14*ρ*K^12 * norm2 a (six N) b := by
  have hh := quadratic_cost a N b (spill_nn a) (spill_sym a) (fun _ hx => spill_row h hx)
  have he := quadratic_cost a N b (lost_nn a) (lost_sym a)
    (fun _ hx => lost_row (capacity_mono h (by omega : N ≤ 2*N+1)) hx)
  let V := ∑ X ∈ six N, ∑ Y ∈ six N, b X*b Y*spill a X Y
  let W := ∑ X ∈ six N, ∑ Y ∈ six N, b X*b Y*lost a X Y
  have hu : increase a N b = 2*blanket a N b + V - 2*W := by
    unfold increase blanket V W
    simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ?_
    rw [stitch_eq];ring
  have hk := h.kp
  have hr := h.rp
  have hw := norm2_nn a (six N) b
  have hp := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [h.large] : 1 ≤ K)
      (by decide : 6 ≤ 12)) hr.le) hw
  change |V| ≤ _ at hh
  change |W| ≤ _ at he
  linarith only [hu,(abs_le.mp hh).1,(abs_le.mp he).2,hp,blanket_nn a N b,
    show 0 ≤ ρ*K^12*norm2 a (six N) b by positivity]

structure Reserve (a : Coin) (N R : ℕ) (δ σ ρ K Ω τ : ℝ) : Prop where
  frame : Frame a N R δ σ ρ K Ω τ
  extra : Capacity a (2*N+1) σ ρ K Ω
  small : 10^14*ρ*K^12 ≤ τ^2

lemma Reserve.coercive (h : Reserve a N R δ σ ρ K Ω τ) (b : M) :
    2*τ*norm2 a (six N) b ≤
      Mosaic.E a R (range N) (poly a (six N) b ^ 2) + τ⁻¹*increase a N b := by
  have hp := h.frame.pos
  have hv := mul_le_mul_of_nonneg_right h.small (norm2_nn a (six N) b)
  have ht := mul_le_mul_of_nonneg_left (h.frame.add_rank b) hp.le
  rw [mul_add,mul_inv_cancel_left₀ hp.ne'] at ht
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add,mul_inv_cancel_left₀ hp.ne']
  linarith only [ht,hv,refund h.extra b]

end Erdos749.Moment.Crown
