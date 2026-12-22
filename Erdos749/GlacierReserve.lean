import Erdos749.GlacierNetwork

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Glacier
open Width Packets Torrent

variable {a b c d e h i j k l m n p q r s t u v w x y z C D U V X Y K L M N R T W H : ℕ}
variable {A : Set ℕ} {F G S : Finset ℕ} {B δ η : ℝ}

variable {τ α : ℝ}

lemma root_drag (h : GlobalCap A B) (hS : (drag s U)^2 * N ≤ S.card^2)
    (ht : √(2*B) ≤ η) :
    drag s U * ((box A N).card:ℝ) ≤ η * S.card := by
  have he : (drag s U:ℝ) * √(N:ℝ) ≤ S.card := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact_mod_cast hS
  have hn := mul_le_mul ht he (by positivity) ((sqrt_nonneg _).trans ht)
  change _ * preCount A N ≤ _
  exact (mul_le_mul_of_nonneg_left (root_count h N)
    (Nat.cast_nonneg _)).trans (by linarith only [hn])

def Reservoir (A : Set ℕ) (B α : ℝ) (u : ℕ) (η : ℝ) :=
  ∀ᶠ L : ℕ in atTop, ∀ M ≥ L,
    ∀ S ⊆ range (u*M), S.Nonempty →
    ∀ (good : Finset ℕ → Prop) (s U : ℕ) (veto : ListAt) (T K : ℕ),
      Admissible good s U → 1 ≤ s → (∀ d, (veto d).card ≤ T) →
      (s:ℝ) * (T+K:ℕ) ≤ α * log (L:ℝ) →
      (drag s U)^2 * (u*M*L) ≤ S.card^2 →
      Supply (box (suffix A M) (u*M*L)) S good s veto K B (η*log (L:ℝ))

theorem reserve (hC : ∀ᶠ n in atTop, (sumRep A n:ℝ) ≤ B)
    {B' : ℝ} (he : Envelope A B' τ)
    (ht : 0 ≤ τ) (hd : 0 ≤ δ) (hg : δ < (A+A).lowerDensity)
    (ha : α < slope δ τ / π) :
    ∃ u : ℕ, 0 < u ∧ ∃ η > (0:ℝ), Reservoir A B' α u η := by
  obtain ⟨B₀,h₀⟩ := global_of_eventual hC
  obtain ⟨u,hu,hu'⟩ := trim h₀ hg
  obtain ⟨D,hD⟩ := tilted hd B' ht
  obtain ⟨η,hη,hh⟩ := runway (M := D) ha B'
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hu'.and he)
  refine ⟨u,hu,η,hη,?_⟩
  filter_upwards [hh,eventually_ge_atTop m,eventually_ge_atTop 1] with
    L hL hl hl' M hM S hS hS' good s U veto T K hw hs hv hT hr
  obtain ⟨hp,hc,hp'⟩ := hm M (hl.trans hM)
  have he' := hD hc hp' hl' (hM.trans (Nat.le_mul_of_pos_left M hu)) (hp _)
  refine earn (hc.box _) hS hS' hw hs hv (root_drag hc hr hL.1) ?_
  rw [← mul_assoc]
  exact hL.2.trans (sub_le_sub (div_le_div_of_nonneg_right he' pi_pos.le) hT)

theorem generic (hc : GlobalCap A B) (ha : 0 ≤ α) (hg : α < 2*(A+A).lowerDensity/π) :
    ∃ u : ℕ, 0 < u ∧ ∃ η > (0:ℝ), Reservoir A B α u η := by
  obtain ⟨δ,hd,hδ⟩ := exists_between (show α*π/2 < (A+A).lowerDensity from by
    linarith only [(lt_div_iff₀ pi_pos).mp hg])
  exact reserve (Eventually.of_forall hc) (base_envelope hc) le_rfl
    ((by positivity : 0 ≤ α*π/2).trans hd.le) hδ
    (by rw [slope,lt_div_iff₀ pi_pos]; linarith only [hd])

theorem nine_rate (hc : ∀ᶠ n in atTop, sumRep A n ≤ 9)
    (hg : 4999/5000 ≤ (A+A).lowerDensity) :
    ∃ u : ℕ, 0 < u ∧ ∃ η > (0:ℝ), Reservoir A 9 (5/2/π) u η := by
  refine reserve (B := 9) (hc.mono fun _ h => by exact_mod_cast h) (nine_envelope hc)
    (by norm_num) (δ := 99979/100000) (by norm_num)
    (lt_of_lt_of_le (by norm_num) hg) ?_
  exact div_lt_div_of_pos_right (by unfold slope; norm_num) pi_pos

end Erdos749.Glacier
