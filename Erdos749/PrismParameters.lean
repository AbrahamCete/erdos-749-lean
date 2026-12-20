import Erdos749.PrismMesh
import Erdos749.PrismPeak

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Prism

open Erdos749.Packets.Lift

variable {a ε : ℝ} {d p l : ℕ}

def eff (d p : ℕ) : ℝ := ((1+2/(p:ℝ))*(1+(1/(d:ℝ))/p)^3)⁻¹
def relief (d : ℕ) : ℝ := (1-2/(d:ℝ))^3
def waste (d : ℕ) : ℝ := 1-(1/(d:ℝ))^3

lemma eff_limit (d : ℕ) : Tendsto (eff d) atTop (𝓝 1) := by
  have he := ((tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).const_add 1).mul
    (((tendsto_const_div_atTop_nhds_zero_nat (1/(d:ℝ))).const_add 1).pow 3)
  unfold eff
  simpa using he.inv₀ (by norm_num)

lemma relief_limit : Tendsto relief atTop (𝓝 1) := by
  unfold relief
  simpa using ((tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).const_sub 1).pow 3

lemma waste_limit (hd : 2 ≤ d) :
    Tendsto (fun l : ℕ => waste d^l) atTop (𝓝 0) := by
  have h : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  have h₁ : 1/(d:ℝ) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  apply tendsto_pow_atTop_nhds_zero_of_lt_one
  · exact sub_nonneg.mpr (pow_le_one₀ (by positivity) h₁)
  unfold waste
  exact sub_lt_self _ (by positivity)

lemma effective (hd : 2 ≤ d) (hp : 7 < p) :
    ((p:ℝ)^2*((d:ℝ)*p)^3)^2 / (area (d*p*p)*(price p (d*p):ℝ)) = eff d p := by
  have hh : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have ht : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  unfold area price eff
  push_cast
  field_simp

lemma saved (hd : 2 ≤ d) (hp : 7 < p) :
    (drop p (d*p) p:ℝ)/price p (d*p) = relief d * eff d p := by
  have hh : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have ht : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  unfold drop price relief eff
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (Nat.mul_le_mul_right p hd)]
  push_cast
  field_simp

lemma panels (hd : 2 ≤ d) (hp : 7 < p) (hprime : p.Prime)
    (ha : 0 ≤ a) (hr : 1-a < relief d * eff d p) :
    ∃ s : Mesh a, p ≤ s.U ∧ (s.F.card:ℝ) = waste d * s.S.card ∧
      (s.S.card:ℝ)^2 / (s.L*(s.U:ℝ)) = eff d p := by
  let _ : Fact p.Prime := ⟨hprime⟩
  obtain ⟨m,hm,_⟩ := admissible hp
  let R := d*p
  have hR : 0 < R := Nat.mul_pos (by omega) hprime.pos
  have h₂ : 2*p ≤ R := Nat.mul_le_mul_right p hd
  let S := panel R m (range R)
  let G := panel R m (band R p)
  have hg : G ⊆ S := panel_sub (band_sub _ _) _ _
  have hs : S.card = p^2*R^3 := by rw [show S = _ from rfl, panel_card (subset_refl _),card_range]
  have hq : G.card = p^2*p^3 := by rw [show G = _ from rfl,panel_card (band_sub _ _),band_card h₂]
  have hu : p ≤ price p R := by
    exact (Nat.le_succ_of_le (Nat.le_succ _)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hv : 0 < (price p (d*p):ℝ) := by exact_mod_cast (hprime.pos.trans_le hu)
  have high (i) (hi : i ∈ S) (hf : i ∉ S \ G) (c : ℕ) (hc : c ≤ 1) :
      ((wide (area (R*p)) S (2*i+c)).card:ℝ) ≤ a*price p R := by
    have hh : i ∈ G := by_contra fun h => hf (mem_sdiff.mpr ⟨hi,h⟩)
    have h₁ : ((wide (area (R*p)) S (2*i+c)).card:ℝ)+drop p R p ≤ price p R :=
      by exact_mod_cast lower hp hm hR hh hc
    have h₃ := (lt_div_iff₀ hv).mp (hr.trans_eq (saved hd hp).symm)
    change (1-a)*(price p R:ℝ) < drop p R p at h₃
    linarith
  refine ⟨⟨area (R*p),S,S \ G,price p R,by unfold area; positivity,hprime.pos.trans_le hu,
    ha,panel_range _ _,sdiff_subset,upper hp hm hR,high⟩,hu,?_,?_⟩
  · change ((S \ G).card:ℝ) = waste d * S.card
    rw [card_sdiff_of_subset hg,Nat.cast_sub (card_le_card hg),hs,hq]
    have hh : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    unfold R waste
    push_cast
    field_simp
  change (S.card:ℝ)^2 / (area (R*p)*(price p R:ℝ)) = eff d p
  rw [hs]
  unfold R
  push_cast
  simpa only [Nat.cast_mul] using effective hd hp

end Erdos749.Moment.Prism
