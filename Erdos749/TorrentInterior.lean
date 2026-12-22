import Erdos749.TorrentCone

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Torrent
open Width Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D K L M N R T W H : ℕ}
variable {A : Set ℕ} {F G S : Finset ℕ} {B δ η : ℝ}

/-!
Two independent parameters: the angular width and the demanded number
of occurrences of the same shift. The latter is achieved inside a
fixed annulus relative to the target, with an ordinary lower density
bound. The inner radius does not depend on the aperture.
-/

lemma density_bill {X : Set ℕ} {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r)
    (hM : 0 < M) (h : ∀ᶠ H : ℕ in atTop, a * H ≤ r * preCount X (M*H)) :
    a ≤ r * (2*M) * X.lowerDensity := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  have hp : (0:ℝ) < M := by positivity
  rw [← div_le_iff₀' (by positivity)]
  apply lower_from_partial
  filter_upwards [eventually_ge_atTop (M * m), eventually_ge_atTop M] with n hn hn'
  let H := n/M
  have hH : m ≤ H := (Nat.le_div_iff_mul_le hM).mpr (by rwa [mul_comm])
  have ht := Nat.div_pos hn' hM
  have hw : (n:ℝ) ≤ 2*M*H := by
    have hu : n < (H+1)*M := (Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_succ_self H)
    exact_mod_cast (show n ≤ 2*M*H from hu.le.trans
      ((Nat.mul_le_mul_right M (show H+1 ≤ 2*H by unfold H; omega)).trans_eq (by ring)))
  have hb : preCount X (M*H) ≤ preCount X n :=
    Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (range_mono (Nat.mul_div_le n M))))
  rw [partial_eq,div_le_div_iff₀ (by positivity)
    (show (0:ℝ)<n by exact_mod_cast hM.trans_le hn')]
  refine (mul_le_mul_of_nonneg_left hw ha).trans ?_
  have hl := (hm _ hH).trans (mul_le_mul_of_nonneg_left hb hr.le)
  linarith only [mul_le_mul_of_nonneg_right hl hp.le]

variable {γ : ℝ}

theorem interior_density (hc : GlobalCap A B) (hγ : 0 < γ)
    (hg : γ < (A+A).lowerDensity * log 2 / π) :
    ∃ U : ℕ, 0 < U ∧ ∃ c > (0:ℝ), ∀ᶠ j : ℕ in atTop, ∀ i : ℕ,
      c * j^2 ≤ (2:ℝ)^(i+j) * (cone A (U*2^j) i (γ*j)).lowerDensity := by
  have ht := log_pos (by norm_num : (1:ℝ)<2)
  let α := 2 * γ / log 2
  have ha : α < 2 * (A+A).lowerDensity / π := by
    rw [show α = _ from rfl, div_lt_div_iff₀ ht pi_pos]
    linarith only [(lt_div_iff₀ pi_pos).mp hg]
  have hp : 0 < α := by unfold α; positivity
  obtain ⟨δ,hd,hδ⟩ := exists_between (show α * π / 2 < (A+A).lowerDensity from by
    linarith only [(lt_div_iff₀ pi_pos).mp ha])
  have hd' : 0 ≤ δ := (by positivity : 0 ≤ α * π / 2).trans hd.le
  obtain ⟨η,he,hh⟩ := slack (δ := δ) (α := α)
    ((lt_div_iff₀ pi_pos).mpr (by linarith only [hd])) B
  obtain ⟨u,hu,hus⟩ := trim hc hδ
  let r := 4 * B^2 + 1
  have hr : 0 < r := by unfold r; positivity
  refine ⟨2*u,by positivity,(η * log 2)^2 / (4*r*u),by positivity,?_⟩
  have hpow : Tendsto (fun j : ℕ => 2^j : ℕ → ℕ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [hpow.eventually hh,hpow.eventually
    (late.eventually_ge_atTop (1/α))] with j hj hk i
  let M := 2*u*2^j*2^i
  let X := cone A (2*u*2^j) i (γ*j)
  have he' : (η * log (↑(2^j:ℕ):ℝ))^2 ≤ r * (2*M) * X.lowerDensity := by
    refine density_bill (by positivity) hr (by unfold M; positivity) ?_
    obtain ⟨m,hm⟩ := eventually_atTop.mp hus
    filter_upwards [eventually_ge_atTop m, eventually_ge_atTop (u*2^i*2^j),
      eventually_gt_atTop 0] with H hH hl hH'
    have hw := cone_bill hH' (show 1 ≤ 2^j from Nat.one_le_iff_ne_zero.mpr (by positivity)) hu hl hd' hc
      (hm _ (hH.trans (Nat.le_mul_of_pos_left H (by positivity : 0 < 2^i))) _)
      ((div_le_iff₀' hp).mp hk) hj.1 hj.2
    have hb : α * log (↑(2^j:ℕ):ℝ) / 2 = γ*j := by
      push_cast
      rw [Real.log_pow]
      unfold α
      field_simp
    rw [hb] at hw
    exact hw.trans (mul_le_mul_of_nonneg_right (by unfold r; linarith : 4*B^2 ≤ r)
      (preCount_nn _ _))
  change (η * log 2)^2 / (4*r*u) * (j:ℝ)^2 ≤ (2:ℝ)^(i+j)*X.lowerDensity
  unfold M at he'
  push_cast at he'
  rw [Real.log_pow] at he'
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),pow_add]
  linarith only [he']

end Erdos749.Torrent
