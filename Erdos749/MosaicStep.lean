import Erdos749.MosaicTariff

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Mosaic

/-!
A single inclusion kernel must handle all choices of targets. The
one-pair step pays for the exceptional choices by an extra small
factor at one previously unforced vertex. Both endpoints can interact
with earlier choices; neither fresh independence nor random supports
are assumed.
-/

variable {X Y S T F : V} {n i j m R L : ℕ} {a : Coin} {δ σ : ℝ}

def Trial (a : Coin) (R L : ℕ) (σ : ℝ) (T : V) (n j : ℕ) :=
  ∀ X ⊆ range L, X.card + 8*T.card + 2*j ≤ R →
    |E a R (range L) (test T X n j) - ideal a T X n j| ≤ amt R σ (order T j) * weight a X

def play (a : Coin) (R L : ℕ) (T X : V) (n j i : ℕ) :=
  if step T X n i then E a R (range L) (test T (extend n i X) n j) else 0

lemma point_error (h : Sparse a δ σ) (hx : X ⊆ range L)
    (hc : X.card + 8*T.card + 2*(j+1) ≤ R) (hn : n < L) (ht : n ∉ T)
    (hl : loss R σ ≤ 1) (hp : Trial a R L σ T n j) (hi : i ∈ slots n) :
    |play a R L T X n j i - expect a T X n j i| ≤
      tariff a R σ T X n i * (64^order T j * weight a X) := by
  have hh := size_grow X n i
  have he := hp (extend n i X) (in_range hx hn hi) (by omega)
  have hw := weight_nonneg a X
  have ha := amt_nonneg R h.size_pos (order T j)
  have H := tariff_le h R T X n i
  have crude (b : ℝ) (hq : a.prob n i ≤ b) (hb : 3*b ≤ tariff a R σ T X n i)
      (hg : step T X n i → wt a (extend n i X) ≤ wt a X * b) :
      |play a R L T X n j i - expect a T X n j i| ≤
        tariff a R σ T X n i * (64^order T j * weight a X) := by
    have hc' : 0 ≤ b := (a.prob_pos _ _).trans hq
    have hv : |play a R L T X n j i| ≤ 2*b*(64^order T j * weight a X) := by
      unfold play
      split
      next hs =>
        apply (trial_bound hl (weight_nonneg a _) he (ideal_bound h _ _ _ _)).trans
        apply (mul_le_mul_of_nonneg_left (weight_up (grow _ _ _) (hg hs))
          (by positivity : 0 ≤ 2*(64:ℝ)^order T j)).trans_eq
        ring
      · rw [abs_zero];positivity
    have hu : 0 ≤ 64^order T j * weight a X := by positivity
    apply (abs_sub _ _).trans
    apply (add_le_add hv ((expect_bound h _ _ _ _ _).trans
      (mul_le_mul_of_nonneg_right hq hu))).trans
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hb]) hu
  by_cases ho : i ∈ banned ∅ X n
  · have hq : a.prob n i ≤ σ := (mul_le_of_le_one_right (a.pos i)
      (a.bound (n-i))).trans (h.pointwise i)
    exact crude σ hq (H.2.1 ho) fun h' => extend_small h hi h'.1
  obtain ⟨hu,hv⟩ := fresh_ends hi ho
  have hf := extend_wt a hi (away_old hu) (away_old hv)
  by_cases g : i ∈ banned T X n
  · exact crude (σ^2) (h.pair n i) (H.2.2 g)
      fun _ => hf.le.trans (mul_le_mul_of_nonneg_left (h.pair n i) (wt_pos a X))
  have he' : step T X n i := ⟨fresh_missing hi g,(fresh_targets ht hi g).1⟩
  rw [play,ite_eq_left he']
  apply (abs_sub_le _ (ideal a T (extend n i X) n j) _).trans
  apply (add_le_add he (expect_close h (by omega) hl ht hi g j)).trans
  rw [← add_mul]
  apply (mul_le_mul_of_nonneg_left (weight_up (grow _ _ _) hf.le) (add_nonneg ha ha)).trans
  exact le_trans (le_of_eq (by unfold amt;ring))
    (mul_le_mul_of_nonneg_right H.1 (by positivity : 0 ≤ 64^order T j * weight a X))

lemma Trial.next (hp : Trial a R L σ T n j) (h : Sparse a δ σ)
    (hl : loss R σ ≤ 1) (hn : n < L) (ht : n ∉ T) : Trial a R L σ T n (j+1) := by
  intro X hx hc
  have hh : (∑ i ∈ slots n, play a R L T X n j i) =
      E a R (range L) (test T X n (j+1)) := (read_next _ _ _ _ _).symm
  rw [← hh,← sum_expect,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun _ hi => point_error h hx hc hn ht hl hp hi)).trans
  rw [← Finset.sum_mul,show order T (j+1) = order T j + 1 by rw [order,order,add_assoc],
    amt_succ]
  apply (mul_le_mul_of_nonneg_right (sum_tariff h (T := T) (X := X) (by omega) (by omega) hl n)
    (mul_nonneg (by positivity) (weight_nonneg _ _))).trans_eq
  unfold amt;ring

end Erdos749.Moment.Mosaic
