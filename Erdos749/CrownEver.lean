import Erdos749.CrownLevel

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Crown

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


/-!
A reserve independent of the horizon. The bound Ω for second mass
is allowed to vary freely with the ambient horizon.
-/

lemma capacity (ha : Control a δ ρ) (hs : 0 < σ) (hσ : σ ≤ ρ) (hr : ρ ≤ 1)
    (hp : ∀ i, a.p i ≤ σ) (hN : N ≤ L) :
    Capacity a N σ ρ Zenith.base (L+1:ℝ) := by
  refine ⟨hs,hσ,hr,base_large,by simp,hp,fun n => (ha.total n).trans
    (by linarith only [ha.pos]),ha.third N,?_⟩
  apply (sum_le_card_nsmul _ _ 1 (fun i _ =>
    pow_le_one₀ (a.pos i) (a.bound i) (n := 2))).trans
  rw [nsmul_eq_mul,card_range,mul_one]
  exact (show (N:ℝ) ≤ L by exact_mod_cast hN).trans (le_add_of_nonneg_right zero_le_one)

lemma forever (ha : Control a δ ρ) (h : Stock a 1 R δ σ)
    (hR : 22 ≤ R) (hσ : σ ≤ ρ) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hb : 16*τ*(2*Zenith.base)^24 ≤ δ^2)
    (hc : 10^14*ρ*Zenith.base^12 ≤ τ^2) (N : ℕ) :
    Reserve a N R δ σ ρ Zenith.base ((2*N+1:ℕ)+1:ℝ) τ := by
  have hh : ρ ≤ τ^2 := by
    have hg := one_le_pow₀ (show 1 ≤ Zenith.base by linarith [base_large]) (n := 12)
    linarith only [hc,mul_le_mul_of_nonneg_left hg ha.positive.le,ha.positive]
  have hu := hh.trans (pow_le_one₀ ht.le ht')
  exact ⟨⟨capacity ha h.size_pos hσ hu h.pointwise (by omega),h,hR,ht,ht',hh,hb⟩,
    capacity ha h.size_pos hσ hu h.pointwise le_rfl,hc⟩

set_option exponentiation.threshold 400 in
lemma grow_overlay {w : ℕ} (h : Control a δ ρ) (hw : 0 < (w:ℝ))
    (hm : 6*(64^5/δ^2)^s*(R+1:ℝ) ≤ w)
    (ht : 0 < τ) (hc : 2^320/τ ≤ w)
    (hp : ∀ i, a.p i ≤ 2/((2*w:ℕ):ℝ)) :
    Overlay a s R δ (2/((2*w:ℕ):ℝ)) τ := by
  have hh := scale_room h.pos hw hm
  have he : 6*amt R (2/((2*w:ℕ):ℝ)) (5*s) ≤ (δ^2)^s := by
    apply le_trans _ hh
    unfold amt loss
    push_cast
    exact le_of_eq (by ring)
  refine ⟨⟨⟨relax h,by push_cast;positivity,hp⟩,?_⟩,he,?_⟩
  · linarith only [he,pow_nonneg (sq_nonneg δ) s]
  rw [← mul_div_assoc,div_le_iff₀ (by push_cast;positivity)]
  push_cast
  linarith only [(div_le_iff₀ ht).mp hc]

lemma investor (hd : 0 < δ) (hd' : δ ≤ 1/512) :
    ∃ τ ρ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ 0 < ρ ∧ 10000000000000000*ρ ≤ δ^2 ∧
      16*τ*(2*Zenith.base)^24 ≤ δ^2 ∧ 10^14*ρ*Zenith.base^12 ≤ τ^2 := by
  let τ := δ^2/(16*(2*Zenith.base)^24)
  let ρ := min (δ^2/10000000000000000) (τ^2/(10^14*Zenith.base^12))
  have hx : 1 ≤ 2*Zenith.base := by linarith [base_large]
  have hx' : 0 < Zenith.base := by linarith [base_large]
  have ht : 0 < τ := by unfold τ;positivity
  have hp : 0 < ρ := by unfold ρ;positivity
  refine ⟨τ,ρ,ht,?_,hp,?_,?_,?_⟩
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [one_le_pow₀ hx (n := 24)]
  · linarith only [show ρ ≤ δ^2/10000000000000000 from min_le_left _ _]
  · unfold τ
    rw [mul_comm (16:ℝ),mul_assoc,div_mul_cancel₀ _ (by positivity)]
  rw [mul_comm (10^14:ℝ),mul_assoc]
  exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)

end Erdos749.Moment.Crown
