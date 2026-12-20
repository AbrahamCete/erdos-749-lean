import Erdos749.ShieldThick
import Erdos749.LocalizeProfile

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa Erdos749.Moment.Prism
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Shield

/-! The fourth-power bound is uniform in the ambient horizon.
No monotonicity of the vertex profile is needed. -/

variable {a ε r u δ : ℝ} {s : Tile a ε} {b : Coin} {L : ℕ}

lemma lanes_bound (hL : 0 < L) (N : ℕ) :
    ∑ i ∈ range N, central (i/L)^4 ≤ 2*L := by
  let f (i) := central (i/L)
  calc
    _ ≤ ∑ i ∈ range N, 2*(f i - f (L+i)) := by
      refine sum_le_sum fun i _ => ?_
      dsimp only [f]
      rw [add_comm L i,Nat.add_div_right _ hL]
      exact (pow_le_pow_of_le_one (central_pos _).le (central_le _) (by decide : 3 ≤ 4)).trans
        (Octa.cubic _)
    _ ≤ _ := by
      rw [← Finset.mul_sum,sum_sub_distrib]
      have he := sum_range_add f N L
      have hh := sum_range_add f L N
      rw [add_comm L N] at hh
      have hb : ∑ i ∈ range L, f i ≤ (L:ℝ) := by
        simpa using sum_le_card_nsmul (range L) f 1 (fun _ _ => central_le _)
      linarith only [he,hh,hb,sum_nonneg (s := range L)
        (fun i _ => show 0 ≤ f (N+i) from (central_pos _).le)]

lemma fourth (h : Pattern u r s b) (hr : 0 ≤ r) (hu : u ≤ 2)
    (hs : (s.L:ℝ) ≤ δ / 4 * s.U^2) (N) :
    ∑ i ∈ range N, b.p i^4 ≤ 8*δ := by
  calc
    _ ≤ ∑ i ∈ range N, r^4*central (i/s.L)^4 := by
      refine sum_le_sum fun i _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (b.pos _) (by
        rw [h.price]
        exact mul_le_mul_of_nonneg_left (pulse_size _ _ _).2 hr) _
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (lanes_bound s.Lpos N) (by positivity)).trans ?_
      have hU : 0 < (s.U:ℝ) := by exact_mod_cast s.Upos
      have h₀ := h.upos
      have ht : r^4 ≤ (4/s.U:ℝ)^2 := by
        rw [show 4=2*2 from rfl, pow_mul,h.scale]
        exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
          (by linarith only [hu]) hU.le) _
      refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_
      field_simp
      linarith

lemma priced (h : Localize.Fits b δ) (hf : ∀ N, ∑ i ∈ range N, b.p i^4 ≤ 8*δ)
    (N) : Priced b (range N) := by
  have hd := h.small
  have h₀ := h.pos
  have h₁ := price_arith (by linarith : 0 ≤ 2-64*δ) (by linarith) (σ := δ/2) (by ring)
  exact Octa.priced (fun i => (h.tiny i).trans (show δ^2 ≤ δ/2 by nlinarith)) h.total
    (by linarith) (by linarith only [hf N,h₁])

end Erdos749.Moment.Shield
