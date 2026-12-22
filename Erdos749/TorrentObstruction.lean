import Erdos749.TorrentInterior

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Torrent
open Width Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D K L M N R T W H : ℕ}
variable {A : Set ℕ} {F G S : Finset ℕ} {B δ η : ℝ}

/-!
Consequences for a putative bounded-cap witness. Even a fixed, arbitrarily
large demand for prior occurrences is compatible with a uniform lower
bound over *all* apertures. The constant and annulus may depend on the
demand and the witness.
-/

lemma density_mono {X Y : Set ℕ} (h : X ⊆ Y) : X.lowerDensity ≤ Y.lowerDensity := by
  have hn : ∀ᶠ n in atTop, 0 ≤ X.partialDensity Set.univ n :=
    Eventually.of_forall fun n => by
      rw [partial_eq]; exact div_nonneg (preCount_nn _ _) (by positivity)
  have he : ∀ᶠ n in atTop, X.partialDensity Set.univ n ≤ Y.partialDensity Set.univ n :=
    Eventually.of_forall fun n => by
      rw [partial_eq,partial_eq]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact Nat.cast_le.mpr (card_le_card fun _ hx =>
        mem_box.mpr ⟨(mem_box.mp hx).1,h (mem_box.mp hx).2⟩)
  exact liminf_le_liminf he (isBoundedUnder_of_eventually_ge hn)
    (isBoundedUnder_of_eventually_le (Eventually.of_forall (partial_le_one Y))).isCoboundedUnder_ge

lemma cone_anti {s t : ℝ} (h : s ≤ t) (A : Set ℕ) (W i : ℕ) :
    cone A W i t ⊆ cone A W i s := by
  rintro n ⟨p,hp,q,hq,h₁,h₂,hl,hr⟩
  exact ⟨p,hp,q,hq,h₁,h₂,hl,h.trans_lt hr⟩

theorem persistent (hc : GlobalCap A B) (hd : 0 < (A+A).lowerDensity) (t : ℝ) :
    ∃ W : ℕ, 0 < W ∧ ∃ c > (0:ℝ), ∀ i : ℕ,
      c ≤ (2:ℝ)^i * (cone A W i t).lowerDensity := by
  have ht := log_pos (by norm_num : (1:ℝ)<2)
  obtain ⟨γ,hγ,hg⟩ := exists_between (by positivity : 0 < (A+A).lowerDensity * log 2 / π)
  obtain ⟨U,hu,c,hc',h⟩ := interior_density hc hγ hg
  obtain ⟨j,hj,hj',hl⟩ := (h.and ((eventually_gt_atTop 0).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (t/γ)))).exists
  refine ⟨U*2^j,by positivity,c*j^2/2^j,by positivity,fun i => ?_⟩
  specialize hj i
  rw [div_le_iff₀ (by positivity)]
  rw [pow_add] at hj
  have hh := density_mono (cone_anti ((div_le_iff₀' hγ).mp hl) A (U*2^j) i)
  exact (hj.trans (mul_le_mul_of_nonneg_left hh (by positivity))).trans_eq (by ring)

theorem sparse_cones {C : ℝ} (hc : ∀ᶠ n in atTop, (sumRep A n:ℝ) ≤ C)
    (h : ∃ t : ℝ, ∀ W : ℕ, 0 < W → ∀ c > (0:ℝ), ∃ i : ℕ,
      (2:ℝ)^i * (cone A W i t).lowerDensity < c) : (A+A).lowerDensity = 0 := by
  obtain ⟨B,hB⟩ := global_of_eventual hc
  obtain ⟨t,ht⟩ := h
  by_contra hn
  obtain ⟨W,hw,c,hc',hh⟩ := persistent hB ((lower_nn _).lt_of_ne (Ne.symm hn)) t
  obtain ⟨i,hi⟩ := ht W hw c hc'
  exact hi.not_ge (hh i)

theorem interior_ceiling {γ : ℝ} (hc : GlobalCap A B) (hγ : 0 < γ)
    (h : ∀ U : ℕ, 0 < U → ∀ c > (0:ℝ), ∃ᶠ j : ℕ in atTop, ∃ i : ℕ,
      (2:ℝ)^(i+j) * (cone A (U*2^j) i (γ*j)).lowerDensity < c * j^2) :
    (A+A).lowerDensity ≤ γ * π / log 2 := by
  by_contra! hh
  have ht := log_pos (by norm_num : (1:ℝ)<2)
  obtain ⟨U,hu,c,hc',hl⟩ := interior_density hc hγ
    ((lt_div_iff₀ pi_pos).mpr ((div_lt_iff₀ ht).mp hh))
  obtain ⟨j,⟨i,hi⟩,hj⟩ := ((h U hu _ hc').and_eventually hl).exists
  exact hi.not_ge (hj i)

end Erdos749.Torrent
