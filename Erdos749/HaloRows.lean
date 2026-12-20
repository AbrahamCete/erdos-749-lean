import Erdos749.HaloQueue
import Erdos749.HaloSwitch

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Halo

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}
  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c d q : M} {τ : ℝ}
  {e f W G₀ X₀ Y₀ : V} {u v t : ℕ}

def cost (a : Coin) (R S G X Y) :=
  ∑ e ∈ G, 4 * |ink a R S e X Y|

def bad (n : ℕ) (X Y e : V) := Fault n X e ∨ Burn (stem n X e) (Y \ (X ∪ e))
def fees (a : Coin) (R S G n X Y) :=
  ∑ e ∈ G, if bad n X Y e then 4 * |ink a R S e X Y| else 0

lemma fee_pos (a : Coin) (R S G n X Y) : 0 ≤ fees a R S G n X Y := by
  apply sum_nonneg; intro e he; split <;> positivity

lemma fee_le (a : Coin) (R S G n X Y) : fees a R S G n X Y ≤ cost a R S G Y X := by
  apply sum_le_sum; intro e he
  rw [ink_sym a R S e Y X]
  split <;> first | exact le_rfl | positivity

lemma Line.max_row (hl : Line n S G c) (h : Capacity a N σ ρ K Ω) (hr : 12 ≤ R)
    (hs : range N ⊆ S) (hx : X ∈ short N) :
    ∑ Y ∈ short N, cost a R S G X Y ≤ K^7 * wt a X := by
  unfold cost
  rw [sum_comm]
  have hh (e) (he : e ∈ G) :
      ∑ Y ∈ short N, 4 * |ink a R S e X Y| ≤ 536870912 * K^6 * wt a (X ∪ e) := by
    rw [← Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left (invoice h hr hs (hl.shape e he) (hl.inside e he)
      hx (subset_refl _) (Or.inr rfl)) (show (0:ℝ) ≤ 4 by norm_num)).trans
    exact le_of_eq (by ring)
  apply (sum_le_sum hh).trans
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (hl.total h (short_iff.mp hx).2) (by positivity)).trans
  have hk := h.kp; have hw := wt_pos a X
  linarith only [mul_le_mul_of_nonneg_right (show 536870912*9 ≤ K by linarith [h.large])
    (show 0 ≤ K^6*wt a X by positivity)]

lemma Line.paid (hl : Line n S G c) (h : Capacity a N σ ρ K Ω) (hr : 12 ≤ R)
    (hs : range N ⊆ S) (hx : X ∈ short N) :
    ∑ Y ∈ short N, fees a R S G n X Y ≤ ρ * K^7 * wt a X := by
  have hk := h.kp; have hw := wt_pos a X; have hp := h.rp
  unfold fees
  rw [sum_comm]
  have hh (e) (he : e ∈ G) :
      (∑ Y ∈ short N, if bad n X Y e then 4 * |ink a R S e X Y| else 0) ≤
        536870912 * K^6 *
          ((if Fault n X e then wt a (X ∪ e) else 0) + ρ * wt a (X ∪ e)) := by
    rw [← sum_filter, ← Finset.mul_sum]
    have hi := hl.shape e he
    have hu := hl.inside e he
    by_cases hf : Fault n X e
    · rw [ite_eq_left hf]
      apply (mul_le_mul_of_nonneg_left (invoice h hr hs hi hu hx
        (filter_subset _ _) (Or.inr rfl)) (show (0:ℝ) ≤ 4 by norm_num)).trans
      rw [mul_add]
      apply le_add_of_le_of_nonneg (le_of_eq (by ring))
      have := wt_pos a (X ∪ e); positivity
    rw [ite_eq_right hf,zero_add]
    apply (mul_le_mul_of_nonneg_left (invoice h hr hs hi hu hx (filter_subset (fun Y => bad n X Y e) _)
      (Or.inl ⟨rfl,fun _ hy => Or.resolve_left (mem_filter.mp hy).2 hf⟩))
      (show (0:ℝ) ≤ 4 by norm_num)).trans
    exact le_of_eq (by ring)
  apply (sum_le_sum hh).trans
  rw [← Finset.mul_sum,sum_add_distrib,← sum_filter,← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (add_le_add (hl.error h (short_iff.mp hx).2)
    (mul_le_mul_of_nonneg_left (hl.total h (short_iff.mp hx).2) hp.le)) (by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_right (show 536870912*(2000000+9) ≤ K by
    linarith [h.large]) (show 0 ≤ ρ*K^6*wt a X by positivity)]

lemma Line.priced (hl : Line n S G c) (h : Capacity a N σ ρ K Ω) (hr : 12 ≤ R)
    (hs : range N ⊆ S) (ht : 0 < τ) (hρ : ρ ≤ τ^2) (b : M) :
    ∑ X ∈ short N, ∑ Y ∈ short N, |b X * b Y| * fees a R S G n X Y ≤
      τ * K^7 * norm2 a (short N) b := by
  have h2 (Y) (hy : Y ∈ short N) : ∑ X ∈ short N, fees a R S G n X Y ≤ K^7 * wt a Y :=
    (sum_le_sum fun X _ => fee_le a R S G n X Y).trans (hl.max_row h hr hs hy)
  have hh := two_rows (fee_pos a R S G n) (fun _ hx => hl.paid h hr hs hx) h2 b b τ
  have hk := h.kp
  have hw := norm2_nn a (short N) b
  apply le_of_mul_le_mul_left _ (show 0 < 2*τ by positivity)
  apply hh.trans
  linarith [mul_le_mul_of_nonneg_right hρ (show 0 ≤ K^7*norm2 a (short N) b by positivity)]

end Erdos749.Moment.Halo
