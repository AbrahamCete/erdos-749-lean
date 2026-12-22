import Erdos749.TorrentAngle

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Torrent
open Width Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D K L M N R T W H : ℕ}
variable {A : Set ℕ} {F G S : Finset ℕ} {B δ η : ℝ}

/-!
The averaged lower bound for dyadic apertures is quadratic in the
number of apertures, rather than linear as for a uniformly Lipschitz
near-diagonal estimate. No natural density limit is assumed.
-/

variable {α γ : ℝ}

lemma unit_slack (hp : L ≤ H) (h : √(2*B) + 1 ≤ η * log (L:ℝ)) :
    √(2*B) * √(↑(H*L):ℝ) ≤ η * log (L:ℝ) * (range H).card := by
  rw [card_range]
  have he : √(↑(H*L):ℝ) ≤ H := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    exact_mod_cast (show H*L ≤ H^2 by rw [sq]; exact Nat.mul_le_mul_left H hp)
  have ht : √(2*B) ≤ η * log (L:ℝ) := by linarith only [h]
  exact mul_le_mul ht he (sqrt_nonneg _) ((sqrt_nonneg _).trans ht)

lemma eventual (A : Set ℕ) (γ : ℝ) (i : ℕ) :
    ∀ᶠ H : ℕ in atTop,
      preCount (packed A γ i) (2^(i+1)*H) ≤ (charge A γ i + 1) * H := by
  let U := packed A γ i
  have hh : ∀ᶠ n : ℕ in atTop, U.partialDensity Set.univ n <
      U.upperDensity + 1/(2:ℝ)^(i+1) :=
    eventually_lt_of_limsup_lt (lt_add_of_pos_right _ (by positivity))
      (isBoundedUnder_of_eventually_le (Eventually.of_forall (partial_le_one U)))
  obtain ⟨k,hk⟩ := eventually_atTop.mp hh
  filter_upwards [eventually_ge_atTop k,eventually_gt_atTop 0] with H hH hp
  have hl := hk (2^(i+1)*H)
    (hH.trans (Nat.le_mul_of_pos_left H (by positivity)))
  rw [partial_eq,div_lt_iff₀ (by positivity)] at hl
  refine hl.le.trans_eq ?_
  push_cast
  change _ = ((2:ℝ)^(i+1) * U.upperDensity + 1) * H
  field_simp

lemma budget (A : Set ℕ) (γ : ℝ) (j : ℕ) :
    ∀ᶠ H : ℕ in atTop,
      ((H + ∑ i ∈ range (j+1), (box (packed A γ i) (2^(i+1)*H)).card : ℕ):ℝ)
        ≤ (j + 2 + ∑ i ∈ range (j+1), charge A γ i) * H := by
  have hh := (eventually_all_finset (range (j+1))
    (p := fun i H => preCount (packed A γ i) (2^(i+1)*H) ≤ (charge A γ i + 1) * H)).mpr
      (fun i _ => eventual A γ i)
  filter_upwards [hh] with H hH
  push_cast
  have he := sum_le_sum hH
  simp only [← Finset.sum_mul, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, mul_one, preCount] at he
  linarith only [he]

theorem arcs (hc : GlobalCap A B) (ha : 0 < α)
    (hg : α < 2 * (A+A).lowerDensity / π) :
    ∃ c > (0:ℝ), ∀ᶠ j : ℕ in atTop,
      c * j ^ 2 ≤ 4 * B^2 * (j + 2 + ∑ i ∈ range (j+1), charge A (α * log 2 / 2) i) := by
  obtain ⟨η,he,h⟩ := crowds hc ha hg
  have ht := log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨(η * log 2)^2,by positivity,?_⟩
  have ht' : Tendsto (fun j : ℕ => 2^j : ℕ → ℕ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht'.eventually h] with j hj
  obtain ⟨H,hH,hw⟩ := ((eventually_ge_atTop (2^j:ℕ)).and
    (budget A (α * log 2 / 2) j)).exists
  have hp : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hu := hj.2 _ hH (range H) Subset.rfl (unit_slack hH hj.1)
  have hb := hu.trans (mul_le_mul_of_nonneg_left
    ((Nat.cast_le.mpr (route hp ha.le A j)).trans hw) (by positivity))
  rw [card_range] at hb
  push_cast at hb
  rw [Real.log_pow] at hb
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<H by positivity)
  linarith only [hb]

end Erdos749.Torrent
