import Erdos749.TorrentWindow

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Torrent
open Width Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D K L M N R T W H : ℕ}
variable {A : Set ℕ} {F G S : Finset ℕ} {B δ η : ℝ}

/-!
Hereditary supersaturation.  A large probe inside [0,H) cannot
concentrate its differences on low-multiplicity shifts, even when both
the probe and the first scale are chosen after seeing A.
-/

variable {α : ℝ}

def rich (A : Set ℕ) (H L : ℕ) (S : Finset ℕ) (α : ℝ) :=
  hot (box A (H*L)) S (α * log (L:ℝ))

lemma late : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma slack (hg : α < 2 * δ / π) (B : ℝ) :
    ∃ η > (0:ℝ), ∀ᶠ L : ℕ in atTop,
      √(2*B) + 1 ≤ η * log (L:ℝ) ∧
      2 * η * log (L:ℝ) ≤
        (2 * δ * log (L:ℝ) - fee δ B) / π - α * log (L:ℝ) := by
  let η := (2 * δ / π - α)/3
  have he : 0 < η := by unfold η; linarith only [hg]
  refine ⟨η,he,?_⟩
  filter_upwards [late.eventually_ge_atTop ((√(2*B) + 1)/η),
    late.eventually_ge_atTop (fee δ B / π / η)] with L h₁ h₂
  rw [div_le_iff₀' he] at h₁ h₂
  refine ⟨h₁,?_⟩
  rw [sub_div, mul_div_right_comm (2 * δ)]
  unfold η at *
  linarith only [h₂]

theorem avalanche (hc : GlobalCap A B) (ha : 0 ≤ α)
    (hg : α < 2 * (A+A).lowerDensity / π) :
    ∃ η > (0:ℝ), ∀ᶠ L : ℕ in atTop,
      √(2*B) + 1 ≤ η * log (L:ℝ) ∧
      ∀ H ≥ L, ∀ S ⊆ range H,
        √(2*B) * √(↑(H*L):ℝ) ≤ η * log (L:ℝ) * S.card →
        (η * log (L:ℝ) * S.card) ^ 2 ≤ 2 * B^2 * H * L * (rich A H L S α).card := by
  obtain ⟨δ,hd,hδ⟩ := exists_between (show α * π / 2 < (A+A).lowerDensity from by
    linarith only [(lt_div_iff₀ pi_pos).mp hg])
  have hd' : 0 ≤ δ := (by positivity : 0 ≤ α * π / 2).trans hd.le
  obtain ⟨η,he,hh⟩ := slack (δ := δ) (α := α)
    ((lt_div_iff₀ pi_pos).mpr (by linarith only [hd])) B
  obtain ⟨n,hn⟩ := eventually_atTop.mp (density_margin hδ)
  refine ⟨η,he,?_⟩
  filter_upwards [hh,eventually_ge_atTop n,eventually_ge_atTop 1] with L hq hl hL
  have ht := log_nonneg (by exact_mod_cast hL : (1:ℝ) ≤ L)
  refine ⟨hq.1,fun H hH S hs hS => ?_⟩
  have hu := uniform hd' (hL.trans hH) hL hH hc
    (fun m hm _ => hn _ (hl.trans (hH.trans hm))) hs (mul_nonneg ha ht)
  refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 2) hu
  refine le_max_of_le_right ?_
  linarith only [hS,mul_le_mul_of_nonneg_right hq.2 (Nat.cast_nonneg S.card)]

theorem whole (hc : GlobalCap A B) (ha : 0 ≤ α)
    (hg : α < 2 * (A+A).lowerDensity / π) :
    ∃ η > (0:ℝ), ∀ᶠ L : ℕ in atTop, ∀ H ≥ L,
      (η * log (L:ℝ)) ^ 2 * H ≤ 2 * B^2 * L * (rich A H L (range H) α).card := by
  obtain ⟨η,he,hh⟩ := avalanche hc ha hg
  refine ⟨η,he,?_⟩
  filter_upwards [hh,eventually_ge_atTop 1] with L hq hL H hH
  have hl : √(↑(H*L):ℝ) ≤ H := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    exact_mod_cast (show H*L ≤ H^2 by rw [sq]; exact Nat.mul_le_mul_left H hH)
  have ht : √(2*B) ≤ η * log (L:ℝ) := by linarith only [hq.1]
  have hw := hq.2 H hH (range H) Subset.rfl (by
    rw [card_range]
    exact mul_le_mul ht hl (sqrt_nonneg _) ((sqrt_nonneg _).trans ht))
  rw [card_range] at hw
  have hp : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  apply le_of_mul_le_mul_left _ hp
  linarith only [hw]

theorem ceiling (hc : GlobalCap A B) (ha : 0 ≤ α)
    (h : ∀ η > (0:ℝ), ∃ᶠ L : ℕ in atTop, ∃ H ≥ L, ∃ S ⊆ range H,
      √(2*B) * √(↑(H*L):ℝ) ≤ η * log (L:ℝ) * S.card ∧
      2 * B^2 * H * L * (rich A H L S α).card < (η * log (L:ℝ) * S.card) ^ 2) :
    (A+A).lowerDensity ≤ π * α / 2 := by
  by_contra! h'
  obtain ⟨η,he,hh⟩ := avalanche hc ha ((lt_div_iff₀ pi_pos).mpr (by linarith only [h']))
  obtain ⟨L,⟨H,hH,S,hs,hS,hb⟩,hl⟩ := ((h η he).and_eventually hh).exists
  exact hb.not_ge (hl.2 _ hH _ hs hS)

end Erdos749.Torrent
