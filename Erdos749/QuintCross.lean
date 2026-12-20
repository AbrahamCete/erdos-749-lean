import Erdos749.QuintBasis

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Quint

variable {X Y S T U J : V} (a : Coin)

def taper (T : V) := ∏ i ∈ T, (1 - 2*a.p i)
def bargain (U J : V) := blank a J * taper a (U \ J)

lemma bargain_bound (U J) : |bargain a U J| ≤ 1 := by
  unfold bargain blank taper
  rw [abs_mul,abs_prod,abs_prod]
  refine (mul_le_of_le_one_left (prod_nonneg fun _ _ => abs_nonneg _) ?_).trans ?_
  · exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => abs_le.mpr ⟨by linarith [a.bound i],by linarith [a.pos i]⟩)
  · exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => abs_le.mpr ⟨by linarith [a.bound i],by linarith [a.pos i]⟩)

lemma split_diff (h : J ⊆ U) (hu : U ⊆ T) :
    wick a (T \ J) = wick a (T \ U) * wick a (U \ J) := by
  have he : T \ J = T \ U ∪ U \ J := by
    ext i
    simp only [mem_union]
    by_cases g : i ∈ U
    · simp [g,hu g]
    · simp [g,show i ∉ J from fun e => g (h e)]
  have hd : Disjoint (T \ U) (U \ J) :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 (mem_sdiff.mp h₂).1
  ext F
  rw [he,Pi.mul_apply,wick,prod_union hd]
  rfl

lemma self_bit (i : ℕ) (F : V) :
    (bit F i - a.p i)^2 = a.p i * (1-a.p i) + (1-2*a.p i)*(bit F i-a.p i) := by
  unfold bit
  split <;> ring

lemma square_wick (U : V) (F : V) :
    wick a U F * wick a U F = ∑ J ∈ U.powerset,
      wt a J * bargain a U J * wick a (U \ J) F := by
  unfold wick
  rw [← sq,← prod_pow,prod_congr rfl (fun i _ => self_bit a i F),prod_add]
  refine sum_congr rfl fun J _ => ?_
  rw [prod_mul_distrib,prod_mul_distrib]
  unfold bargain taper wt blank
  ring

lemma shared_sub (X Y : V) : shared X Y ⊆ X ∪ Y :=
  fun _ h => mem_union_left _ (mem_inter.mp h).1

lemma wick_mul (X Y : V) :
    wick a X * wick a Y = ∑ J ∈ (shared X Y).powerset,
      (wt a J * bargain a (shared X Y) J) • wick a ((X ∪ Y) \ J) := by
  ext F
  have he : wick a X F * wick a Y F =
      wick a ((X ∪ Y) \ shared X Y) F * (wick a (shared X Y) F * wick a (shared X Y) F) := by
    rw [← mul_assoc]
    unfold wick
    rw [prod_sdiff (shared_sub X Y)]
    exact prod_union_inter.symm
  rw [Pi.mul_apply,he,square_wick,Finset.mul_sum,Finset.sum_apply]
  refine sum_congr rfl fun J hJ => ?_
  rw [split_diff a (mem_powerset.mp hJ) (shared_sub X Y),Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
  ring

lemma cross_wick (hx : X ⊆ S) (hy : Y ⊆ S) (hc : (X ∪ Y).card ≤ 10) :
    psi a S (wick a X * wick a Y) = wt a (X ∪ Y) *
      ∑ J ∈ (shared X Y).powerset, bargain a (shared X Y) J * adjusted ((X ∪ Y) \ J) := by
  rw [wick_mul,map_sum,Finset.mul_sum]
  refine sum_congr rfl fun J hJ => ?_
  have h₁ : (X ∪ Y) \ J ⊆ S := sdiff_subset.trans (union_subset hx hy)
  have h₂ : wt a ((X ∪ Y) \ J) * wt a J = wt a (X ∪ Y) :=
    prod_sdiff ((mem_powerset.mp hJ).trans (shared_sub X Y))
  rw [map_smul,smul_eq_mul,centre a h₁ ((card_le_card sdiff_subset).trans hc),← h₂]
  ring

lemma diagonal (hx : X ⊆ S) (hc : X.card ≤ 5) :
    psi a S (wick a X * wick a X) = variance a X := by
  rw [cross_wick a hx hx (by rw [union_self];omega),shared,inter_self,union_self,sum_eq_single_of_mem X
    (mem_powerset.mpr (subset_refl _))]
  · have hh : bump ∅ = 0 := bump_small (by simp)
    have hz : fine ∅ = 0 := fine_small (by simp)
    simp [bargain,taper,adjusted,coeff,hz,hh,variance]
  · intro J hJ hn
    have hg : (X \ J).card < 8 := (card_le_card sdiff_subset).trans_lt (by omega)
    have ht : X \ J ≠ ∅ :=
      fun g => hn (Subset.antisymm (mem_powerset.mp hJ) (sdiff_eq_empty_iff_subset.mp g))
    simp [adjusted,coeff,bump_small hg,fine_small (show (X \ J).card < 10 by omega),ht]

lemma different (hx : X ⊆ S) (hy : Y ⊆ S) (hne : X ≠ Y) (hc : (X ∪ Y).card ≤ 10) :
    psi a S (wick a X * wick a Y) = wt a (X ∪ Y) *
      ((∑ J ∈ (shared X Y).powerset, bargain a (shared X Y) J * bump ((X ∪ Y) \ J)) +
        bargain a (shared X Y) ∅ * fine (X ∪ Y)) := by
  rw [cross_wick a hx hy hc]
  congr 1
  have he : (∑ J ∈ (shared X Y).powerset, bargain a (shared X Y) J * fine ((X ∪ Y) \ J)) =
      bargain a (shared X Y) ∅ * fine (X ∪ Y) := by
    rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
    · simp
    intro J hJ hn
    have hh := (mem_powerset.mp hJ).trans (shared_sub X Y)
    have hg : ((X ∪ Y) \ J).card < 10 := by
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
      rw [card_sdiff_of_subset hh]; omega
    rw [fine_small hg,mul_zero]
  rw [← he,← sum_add_distrib]
  refine sum_congr rfl fun J hJ => ?_
  have he : (X ∪ Y) \ J ≠ ∅ := by
    intro g
    have he := (sdiff_eq_empty_iff_subset.mp g).trans (mem_powerset.mp hJ)
    exact hne (Subset.antisymm (fun _ hx => (mem_inter.mp (he (mem_union_left _ hx))).2)
      (fun _ hy => (mem_inter.mp (he (mem_union_right _ hy))).1))
  simp [adjusted,coeff,he,mul_add]

end Erdos749.Moment.Quint
