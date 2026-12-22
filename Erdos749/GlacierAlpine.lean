import Erdos749.GlacierAtlas

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Glacier
open Width Packets Torrent

variable {a b c d e h i j k l m n p q r s t u v w x y z C D U V X Y K L M N R T W H : ℕ}
variable {A : Set ℕ} {F G S : Finset ℕ} {B δ η : ℝ}

lemma snow_cut (hr : 0 < r) (ht : snow t^r ≤ N) :
    ∃ m ≥ t, snow m^r ≤ N ∧ N < snow (m+1)^r := by
  let k := Nat.log 2 N / r
  have hn := (by unfold snow; positivity : 0 < snow t^r).trans_le ht
  unfold snow at *
  rw [← pow_mul] at ht
  have he : t^2 ≤ k := (Nat.le_div_iff_mul_le hr).mpr (Nat.le_log_of_pow_le (by decide) ht)
  refine ⟨k.sqrt, Nat.le_sqrt.mpr (by rwa [← sq]), ?_,?_⟩
  · rw [← pow_mul]
    exact Nat.pow_le_of_le_log hn.ne' ((Nat.le_div_iff_mul_le hr).mp
      (by rw [sq]; exact Nat.sqrt_le k))
  · rw [← pow_mul]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).trans_le
      (Nat.pow_le_pow_right (by decide) ((Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_sqrt' k)))

lemma bridge (hm : 1 ≤ m) (hh : 3*(r*D) ≤ m) (hr : r*D < p*(D+1)) :
    (snow (m+1)^r)^D ≤ (snow m^p)^(D+1) := by
  unfold snow
  repeat rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have he := Nat.mul_le_mul_left (m^2) (show r*D+1 ≤ p*(D+1) from hr)
  have ht := Nat.mul_le_mul_right m hh
  have hl := Nat.mul_le_mul_left (r*D) hm
  linarith only [he,ht,hl]

lemma convert_scales {X : Set ℕ} (hr : 0 < r) (hp : r*D < p*(D+1))
    (hx : ∀ᶠ m : ℕ in atTop, snow m^p ≤ (box X (snow m^r)).card) :
    ∀ᶠ N : ℕ in atTop, N^D ≤ (box X N).card^(D+1) := by
  obtain ⟨t,ht⟩ := eventually_atTop.mp (hx.and ((eventually_ge_atTop (3*(r*D))).and
    (eventually_ge_atTop 1)))
  filter_upwards [eventually_ge_atTop (snow t^r)] with N hN
  obtain ⟨m,hm,h₁,h₂⟩ := snow_cut hr hN
  obtain ⟨hh,hj,hk⟩ := ht m hm
  refine (Nat.pow_le_pow_left h₂.le D).trans ((bridge hk hj hp).trans
    (Nat.pow_le_pow_left (hh.trans (card_le_card ?_)) _))
  exact filter_subset_filter _ (range_mono h₁)

/-- Arbitrary subpower slack in the count of targets with *growing*
two-sided, scale-confined, mutually recycled dissociated patterns. -/
theorem abundant (hc : ∀ᶠ n in atTop, (sumRep A n:ℝ) ≤ B)
    (hg : 0 < (A+A).lowerDensity) (D : ℕ) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ᶠ N : ℕ in atTop, N^D ≤ (box (alpine A D r) N).card^(D+1) := by
  obtain ⟨B',hb⟩ := global_of_eventual hc
  obtain ⟨α,hα,hg'⟩ := exists_between (by positivity : 0 < 2*(A+A).lowerDensity/π)
  obtain ⟨u,hu,η,hη,hh⟩ := generic hb hα.le hg'
  obtain ⟨j,hj⟩ := atlas hh hu hα hη
  let p := (j+34)*(D+1)
  have hp : j+34 ≤ p := Nat.le_mul_of_pos_right _ (by omega)
  have hd : (j+2)*D ≤ p := Nat.mul_le_mul (by omega) (by omega)
  exact ⟨p+j+3,by omega,convert_scales (by omega) (by unfold p; nlinarith) (hj D p hp hd)⟩

theorem subpower_obstruction (hc : ∀ᶠ n in atTop, (sumRep A n:ℝ) ≤ B)
    (h : ∃ D : ℕ, ∀ r : ℕ, 1 ≤ r → ∃ᶠ N : ℕ in atTop,
      (box (alpine A D r) N).card^(D+1) < N^D) : (A+A).lowerDensity = 0 := by
  obtain ⟨D,hD⟩ := h
  by_contra hn
  obtain ⟨r,hr,hh⟩ := abundant hc ((lower_nn _).lt_of_ne (Ne.symm hn)) D
  obtain ⟨n,h₁,h₂⟩ := ((hD r hr).and_eventually hh).exists
  exact h₁.not_ge h₂

end Erdos749.Glacier
