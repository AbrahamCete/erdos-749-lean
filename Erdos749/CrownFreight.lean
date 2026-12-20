import Erdos749.CrownSplice

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Crown

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


def packages (a : Coin) (N k : ℕ) (X : V) :=
  (powersetCard k (range (2*N+1))).filter (joint a X (2*N+1))

def bill (a : Coin) (N k : ℕ) (X T : V) :=
  weightSum a (above (packages a N k X) T)

lemma packages_bound (h : Capacity a (2*N+1) σ ρ K Ω) (hx : X.card ≤ 9)
    (hk : k ≤ 8) (C : Finset V) :
    ∑ T ∈ C, bill a N k X T ≤ 1024*ρ*K^12 := by
  let G := packages a N k X
  have hh : weightSum a G ≤ 4*ρ*K^12 :=
    joint_range h hx (fun _ hd => (mem_filter.mp hd).2)
  change ∑ T ∈ C, ∑ D ∈ above G T, wt a D ≤ _
  rw [turnover (fun _ D => wt a D)]
  apply le_trans _ (show (256:ℝ)*weightSum a G ≤ 1024*ρ*K^12 from
    (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 256)).trans (le_of_eq (by ring)))
  rw [weightSum,mul_sum]
  refine sum_le_sum fun D hd => ?_
  have he : D.card = k := (mem_powersetCard.mp (mem_filter.mp hd).1).2
  have hu : (below C D).card ≤ 256 := by
    refine (card_le_card (show below C D ⊆ D.powerset from fun _ ht =>
      mem_powerset.mpr (below_iff.mp ht).2)).trans ?_
    rw [card_powerset,he];exact Nat.pow_le_pow_right (by decide) hk
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (wt_pos a D)

def loads (a : Coin) (N : ℕ) (X : V) :=
  (powersetCard 8 (range (2*N+1))).filter (joint a X (2*N+1))

def invoice (a : Coin) (N : ℕ) (X T : V) :=
  weightSum a (above (loads a N X) T)

lemma loads_bound (h : Capacity a (2*N+1) σ ρ K Ω) (hx : X.card ≤ 6) :
    ∑ T ∈ six N, invoice a N X T ≤ 1024*ρ*K^12 := by
  exact packages_bound h (hx.trans (by decide)) (k:=8) (by decide) (six N)

def splits (X T : V) := (((X ∪ T).powerset.erase X).erase T)

lemma splits_size (hx : X.card ≤ 6) (ht : T.card ≤ 6) : (splits X T).card ≤ 4096 := by
  have he : (X ∪ T).card ≤ 12 := (card_union_le _ _).trans (by omega)
  apply (card_le_card ((erase_subset _ _).trans (erase_subset _ _))).trans
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide) he

lemma travel_all (a : Coin) (hx : X ⊆ range N) (ht : T ⊆ range N) (he : 6 ≤ X.card)
    (hd : Disjoint X T) (hy : Y ∈ (X ∪ T).powerset) (hnx : Y ≠ X) (hnt : Y ≠ T) :
    wt a T * shadow a Y ((X ∪ T) \ Y) ≤ bill a N (14-X.card) X T := by
  let W := X ∪ T
  let Z := W \ Y
  have hr : W ⊆ range N := union_subset hx ht
  have hs : X ∪ T = Y ∪ Z := (union_sdiff_of_subset (mem_powerset.mp hy)).symm
  have hf : X ≠ Z := by
    intro hz
    have hh : W \ Z = Y := Finset.sdiff_sdiff_eq_self (mem_powerset.mp hy)
    rw [← hz,show W \ X = T from union_sdiff_cancel_left hd] at hh
    exact hnt hh.symm
  let C := common Y Z
  have hu (I) (hi : I ∈ C) : I ∪ T ∈ above (packages a N (14-X.card) X) T ∧ Disjoint I T := by
    obtain ⟨h,g⟩ := common_iff.mp hi
    obtain ⟨hh,hj⟩ := splice_big (a := a) h g disjoint_sdiff hd hs he hnx.symm hf hr
    refine ⟨above_iff.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,hh⟩,
      subset_union_right⟩,hj⟩
    · exact union_subset (h.within ((mem_powerset.mp hy).trans hr))
        (ht.trans (range_mono (by omega)))
    have hh := congrArg Finset.card hs
    rw [card_union_of_disjoint hd,card_union_of_disjoint disjoint_sdiff,h.six,g.six] at hh
    rw [card_union_of_disjoint hj,h.two];omega
  rw [shadow,weightSum,mul_sum,bill,weightSum]
  refine sum_le_sum_of_injOn (fun I => I ∪ T) ?_ ?_ ?_ (fun _ _ _ => wt_pos a _)
  · intro I hi J hj e
    have h1 := union_sdiff_cancel_right (hu _ hi).2
    have h2 := union_sdiff_cancel_right (hu _ hj).2
    change I ∪ T = J ∪ T at e
    rw [e,h2] at h1
    exact h1.symm
  · intro D hd'
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hd'
    exact (hu I hi).1
  intro I hi
  change _ ≤ wt a (I ∪ T)
  rw [wt,wt,wt,prod_union (hu _ hi).2,mul_comm]

lemma travel (a : Coin) (hx : X ∈ six N) (ht : T ∈ six N) (he : X.card = 6)
    (hd : Disjoint X T) (hy : Y ∈ splits X T) :
    wt a T * shadow a Y ((X ∪ T) \ Y) ≤ invoice a N X T := by
  obtain ⟨hnt,hy⟩ := mem_erase.mp hy
  obtain ⟨hnx,hy⟩ := mem_erase.mp hy
  have hh := travel_all a (small_iff.mp hx).1 (small_iff.mp ht).1 he.ge hd hy hnx hnt
  rw [he] at hh
  exact hh

def spill (a : Coin) (X T : V) :=
  if clear X T ∧ X.card = 6 ∧ T.card = 6 then
    wt a X * wt a T * ∑ Y ∈ splits X T, shadow a Y ((X ∪ T) \ Y)
  else 0

lemma spill_nn (a : Coin) (X T : V) : 0 ≤ spill a X T := by
  rw [spill]; split
  · exact mul_nonneg (mul_nonneg (wt_pos a X) (wt_pos a T))
      (sum_nonneg fun _ _ => shadow_nn a _ _)
  exact le_rfl

lemma spill_sym (a : Coin) (X T : V) : spill a X T = spill a T X := by
  have he : clear X T ∧ X.card = 6 ∧ T.card = 6 ↔ clear T X ∧ T.card = 6 ∧ X.card = 6 := by
    rw [clear_flip,and_comm (a := X.card = 6)]
  have hs : splits X T = splits T X := by
    unfold splits; rw [union_comm,erase_right_comm]
  unfold spill
  split
  next hh =>
    rw [ite_eq_left (he.mp hh),hs,union_comm,mul_comm (wt a X)]
  next hh => rw [ite_eq_right (mt he.mpr hh)]

lemma spill_row (h : Capacity a (2*N+1) σ ρ K Ω) (hx : X ∈ six N) :
    ∑ T ∈ six N, spill a X T ≤ 10^7*ρ*K^12*wt a X := by
  have hp := (small_iff.mp hx).2
  have hk := h.kp
  have hr := h.rp
  have hw := wt_pos a X
  have hu (T) (ht : T ∈ six N) :
      spill a X T ≤ wt a X * (4096 * invoice a N X T) := by
    have hm : 0 ≤ invoice a N X T := by
      unfold invoice weightSum; exact sum_nonneg fun D _ => wt_pos a D
    rw [spill]
    split
    next hh =>
      rw [mul_assoc, mul_sum]
      apply mul_le_mul_of_nonneg_left _ hw
      apply (sum_le_card_nsmul _ _ _ fun Y hy => travel a hx ht hh.2.1 hh.1.1 hy).trans
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast splits_size hp (small_iff.mp ht).2) hm
    exact mul_nonneg hw (mul_nonneg (by norm_num) hm)
  apply (sum_le_sum hu).trans
  rw [← mul_sum,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (loads_bound h hp)
    (by norm_num : (0:ℝ) ≤ 4096)) hw).trans ?_
  linarith only [show 0 ≤ wt a X * ρ * K^12 by positivity]

end Erdos749.Moment.Crown
