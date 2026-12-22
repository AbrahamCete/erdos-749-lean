import Erdos749.GroveAdaptive

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Grove
open Larch Fjord Trellis Harbor Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D H J K L M N R T W : ℕ}

/-! Locate a genuine density dip. The optimistic peak profile describes
upper density only, even when it holds in every terminal power window. -/

variable {f : ℕ → ℕ} {A : Set ℕ}

lemma Shield.dip (h : Shield A f) (hf : Monotone f) (ha : a ∈ centers f) :
    (box (A+A) (4^a)).card * 4^(tilt f a) ≤ 4^a := by
  have hc : box (A+A) (4^a) ⊆ range (4^(a-tilt f a)) := by
    intro t ht
    obtain ⟨hl,hh⟩ := mem_box.mp ht
    obtain ⟨b,hb,hb'⟩ := h t (sumRep_pos.mpr hh)
    have h₁ : b < a := (Nat.pow_lt_pow_iff_right (by decide : 1 < 4)).mp (hb'.1.trans_lt hl)
    have h₂ := mesh_step hf ha hb.1 h₁
    have := room_pos f b
    apply mem_range.mpr
    apply hb'.2.trans_le
    exact Nat.pow_le_pow_right (by decide) (by unfold width tilt; omega)
  apply (Nat.mul_le_mul_right _ ((card_le_card hc).trans_eq (card_range _))).trans
  have hg : tilt f a ≤ a := ((meshes hf).gap a).trans (Nat.div_le_self ..)
  rw [← pow_add,Nat.sub_add_cancel hg]

lemma Shield.lower (h : Shield A f) (hf : Monotone f) (hs : ∀ i, f i ≤ i/2) :
    (A+A).lowerDensity = 0 := by
  apply le_antisymm _ (lower_from_partial (Eventually.of_forall
    (fun n => by rw [partial_eq,preCount]; positivity)))
  by_contra! hp
  let δ := (A+A).lowerDensity / 2
  have hd : 0 < δ := half_pos hp
  obtain ⟨N,hN⟩ := eventually_atTop.mp (density_margin (S:=A+A) (d:=δ)
    (half_lt_self hp))
  obtain ⟨m,hm⟩ := exists_nat_gt (1/δ)
  let k := N+10000*m
  let a := 2^k
  have hb : band a = k := band_pow _
  have ha : a ∈ centers f := by
    refine ⟨by unfold a; positivity,?_⟩
    rw [mesh,hb]
    exact Nat.pow_dvd_pow _ (Nat.sub_le ..)
  have he : N ≤ 4^a := by
    have h₁ : N ≤ k := Nat.le_add_right ..
    exact h₁.trans (Nat.lt_two_pow_self.le.trans (Nat.lt_pow_self (by decide : 1 < 4)).le)
  have ht : m ≤ tilt f a := by
    rw [tilt,mesh,hb,Nat.le_div_iff_mul_le (by decide)]
    apply le_trans _ (Nat.lt_two_pow_self (n:=k-f k)).le
    have := hs k
    unfold k at *
    omega
  have hl := hN _ he
  have hu : preCount (A+A) (4^a) * ((4:ℝ)^(tilt f a)) ≤ ↑(4^a : ℕ) := by
    unfold preCount
    exact_mod_cast h.dip hf ha
  have hh : 1 < δ * (4:ℝ)^(tilt f a) := by
    have h₁ : (m:ℝ) ≤ (4:ℝ)^(tilt f a) := by
      exact_mod_cast ht.trans (Nat.lt_pow_self (by decide : 1 < 4)).le
    rw [mul_comm]
    exact (div_lt_iff₀ hd).mp (hm.trans_le h₁)
  have ht' := mul_lt_mul_of_pos_right hh (show (0:ℝ) < ↑(4^a : ℕ) by positivity)
  have hl' := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (4:ℝ)^(tilt f a))
  linarith

end Erdos749.Grove
