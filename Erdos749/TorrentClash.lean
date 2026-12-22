import Erdos749.TorrentRectangle

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Torrent
open Width Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D K L M N R T W H : ℕ}
variable {A : Set ℕ} {F G S : Finset ℕ} {B δ η : ℝ}

/-!
Simultaneous crowding of split points at many sum targets. The charge
is proportional to |S| rather than |S|²/N, because each hot difference
is crossed with *all* its other witnesses.
-/

variable {k α : ℝ}

lemma unit_le (S : Finset ℕ) (d : ℤ) :
    weight S (fun _ => 1) d ≤ S.card := by
  simpa only [norm, one_pow, sum_const, nsmul_eq_mul, mul_one]
    using weight_le S (fun _ => 1) d

lemma unit_sq (F S : Finset ℕ) (k : ℝ) :
    ∑ d ∈ hot F S k, weight S (fun _ => 1) d ^ 2 ≤ (S.card:ℝ)^3 := by
  have hn := weight_nn (S := S) (f := fun _ => 1) (fun _ _ => zero_le_one)
  have he : ∑ d ∈ hot F S k, weight S (fun _ => 1) d ≤ (S.card:ℝ)^2 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i _ _ => hn i)) ?_
    rw [weights]; simp [totalMass]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right he (Nat.cast_nonneg S.card)).trans_eq ?_)
  · rw [Finset.sum_mul]
    exact sum_le_sum fun d _ => by
      rw [sq]; exact mul_le_mul_of_nonneg_left (unit_le _ _) (hn _)
  · ring

lemma near (hd : 0 ≤ δ) (h : Coverage δ A H N) (hs : S ⊆ range H)
    (hk : 1 ≤ k) (hc : BoundedRep (box A N) B) :
    bill δ k A H N S (fun _ => 1) ^ 2 ≤
      (S.card:ℝ)^3 * (4 * B^2 * (crowd (box A N) S k).card) := by
  let F := box A N
  let U := hot F S k
  let f := fun _ : ℕ => (1:ℝ)
  have hf (i : ℕ) (_ : i ∈ S) : 0 ≤ f i := zero_le_one
  have hh := bill_le hd h hs (zero_le_one.trans hk) hf
  refine (pow_le_pow_left₀ (le_max_left _ _) hh 2).trans ?_
  exact (sum_mul_sq_le_sq_mul_sq U (weight S f) (delta F)).trans
    (mul_le_mul (unit_sq F S k) (crowd_energy hk hc _)
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

theorem clashes (hd : 0 ≤ δ) (h : Coverage δ A H N) (hs : S ⊆ range H)
    (hk : 1 ≤ k) (hc : BoundedRep (box A N) B) (he : 0 ≤ η)
    (hg : (k + 2 * η) * π ≤ pressure δ A H N)
    (hm : preCount A N ≤ η * S.card) :
    η^2 * S.card ≤ 4 * B^2 * (crowd (box A N) S k).card := by
  by_cases hz : S.card = 0
  · rw [hz,Nat.cast_zero,mul_zero]
    positivity
  have hu : η * S.card ^ 2 ≤ bill δ k A H N S (fun _ => 1) := by
    refine le_max_of_le_right ?_
    simp only [totalMass, norm, one_pow, sum_const, nsmul_eq_mul, mul_one]
    linarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀ pi_pos).mpr hg)
      (sq_nonneg (S.card:ℝ)), mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg S.card)]
  have hw := (pow_le_pow_left₀ (by positivity) hu 2).trans (near hd h hs hk hc)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < S.card^3 by positivity)
  linarith only [hw]

theorem crowds (hc : GlobalCap A B) (ha : 0 < α)
    (hg : α < 2 * (A+A).lowerDensity / π) :
    ∃ η > (0:ℝ), ∀ᶠ L : ℕ in atTop,
      √(2*B) + 1 ≤ η * log (L:ℝ) ∧
      ∀ H ≥ L, ∀ S ⊆ range H,
        √(2*B) * √(↑(H*L):ℝ) ≤ η * log (L:ℝ) * S.card →
        (η * log (L:ℝ))^2 * S.card ≤
          4 * B^2 * (crowd (box A (H*L)) S (α * log (L:ℝ))).card := by
  obtain ⟨δ,hd,hδ⟩ := exists_between (show α * π / 2 < (A+A).lowerDensity from by
    linarith only [(lt_div_iff₀ pi_pos).mp hg])
  have hd' : 0 ≤ δ := (by positivity : 0 ≤ α * π / 2).trans hd.le
  obtain ⟨η,he,hh⟩ := slack (δ := δ) (α := α)
    ((lt_div_iff₀ pi_pos).mpr (by linarith only [hd])) B
  obtain ⟨n,hn⟩ := eventually_atTop.mp (density_margin hδ)
  refine ⟨η,he,?_⟩
  filter_upwards [hh,eventually_ge_atTop n,eventually_ge_atTop 1,
    late.eventually_ge_atTop (1/α)] with L hq hl hL ht
  have hw := log_nonneg (by exact_mod_cast hL : (1:ℝ) ≤ L)
  refine ⟨hq.1,fun H hH S hs hS => ?_⟩
  refine clashes hd' (fun m hm _ => hn _ (hl.trans (hH.trans hm))) hs
    ((div_le_iff₀' ha).mp ht) (hc.box _) (mul_nonneg he.le hw) ?_
    ((root_count hc _).trans hS)
  refine le_trans ?_ (rate hd' (hL.trans hH) hL hH hc)
  rw [← le_div_iff₀ pi_pos]
  linarith only [hq.2]

end Erdos749.Torrent
