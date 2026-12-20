import Erdos749.OctaKernel

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Octa

/-! A four-set X uses two, three or four orbits of reflection in
a balanced eight-set. With two orbits its centre is already determined;
with three the centre is a sum of two elements of X; with four the
other four-set is its exact reflection. -/

variable {S X Y U T : V} {n i : ℕ}

def low (n i : ℕ) := min i (n-i)
def orbits (n : ℕ) (X : V) := X.image (low n)
def added (n : ℕ) (X Y : V) := orbits n (X ∪ Y) \ orbits n X
def fixed (n : ℕ) (X : V) := ends n (orbits n X) \ X
def Sweep (n : ℕ) (X Y : V) :=
  ∃ U, U ⊆ slots n ∧ U.card = 4 ∧ X ∪ Y = ends n U

lemma mate (hU : U ⊆ slots n) (hi : i ∈ ends n U) :
    i ≤ n ∧ low n i ∈ U ∧ n-i ∈ ends n U := by
  obtain h|h := mem_union.mp hi
  · have hs := (slot n i).mp (hU h)
    exact ⟨by omega,by simpa [low,min_eq_left hs.le],(ends_test (hU h) hU).2.mpr h⟩
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have hs := (slot n j).mp (hU hj)
    rw [low,Nat.sub_sub_self (by omega : j ≤ n),min_eq_right hs.le]
    exact ⟨by omega,hj,(ends_test (hU hj) hU).1.mpr hj⟩

lemma orbits_le (hU : U ⊆ slots n) (hX : X ⊆ ends n U) : orbits n X ⊆ U :=
  image_subset_iff.mpr fun _ hi => (mate hU (hX hi)).2.1

lemma orbits_full (hU : U ⊆ slots n) : orbits n (ends n U) = U := by
  apply Subset.antisymm (orbits_le hU (subset_refl _))
  intro i hi
  exact mem_image.mpr ⟨i,(ends_test (hU hi) hU).1.mpr hi,min_eq_left
    ((slot n i).mp (hU hi)).le⟩

lemma covered (hU : U ⊆ slots n) (hX : X ⊆ ends n U) : X ⊆ ends n (orbits n X) := by
  intro i hi
  have hh : low n i ∈ orbits n X := mem_image_of_mem _ hi
  rcases le_total i (n-i) with h|h
  · rw [low,min_eq_left h] at hh
    exact mem_union_left _ hh
  · rw [low,min_eq_right h] at hh
    exact mem_union_right _ (mem_image.mpr ⟨n-i,hh,Nat.sub_sub_self (mate hU (hX hi)).1⟩)

lemma ends_sub (h : T ⊆ U) : ends n T ⊆ ends n U :=
  union_subset_union h (image_subset_image h)

lemma ends_union (n : ℕ) (T U : V) : ends n (T ∪ U) = ends n T ∪ ends n U := by
  simp only [ends,image_union]
  ac_rfl

lemma ends_disjoint (ht : T ⊆ slots n) (hu : U ⊆ slots n) (h : Disjoint T U) :
    Disjoint (ends n T) (ends n U) :=
  disjoint_left.mpr fun _ hi hj => disjoint_left.mp h (mate ht hi).2.1 (mate hu hj).2.1

lemma ends_sum (ht : T ⊆ slots n) : ∑ i ∈ ends n T, i = T.card*n := by
  rw [ends,sum_union (Exposure.left_away ht ht),sum_image (Exposure.images ht),← sum_add_distrib]
  calc
    _ = ∑ _ ∈ T, n := sum_congr rfl fun i hi => by
      have := (slot n i).mp (ht hi)
      omega
    _ = _ := by simp

lemma Sweep.balanced (h : Sweep n X Y) : Balanced (X ∪ Y) := ⟨n,h⟩

lemma Sweep.bins (h : Sweep n X Y) (hx : X.card = 4) :
    2 ≤ (orbits n X).card ∧ (orbits n X).card ≤ 4 := by
  obtain ⟨U,hu,hc,he⟩ := h
  have hs : X ⊆ ends n U := subset_union_left.trans_eq he
  have hl := card_le_card (covered hu hs)
  have ho := orbits_le hu hs
  rw [ends_card (ho.trans hu)] at hl
  exact ⟨by omega,(card_le_card ho).trans_eq hc⟩

lemma Sweep.determined (h : Sweep n X Y) (hx : X.card = 4) (ht : (orbits n X).card = 2) :
    n = (∑ i ∈ X, i)/2 := by
  obtain ⟨U,hu,hc,he⟩ := h
  have hs : X ⊆ ends n U := subset_union_left.trans_eq he
  have ho := (orbits_le hu hs).trans hu
  have hz : X = ends n (orbits n X) := eq_of_subset_of_card_le (covered hu hs)
    (by rw [hx,ends_card ho,ht])
  have hw := ends_sum ho
  rw [← hz,ht] at hw
  omega

lemma Sweep.few {k : ℕ} (h : Sweep n X Y) (hx : X.card = k) (ht : (orbits n X).card < k) :
    n ∈ (X ×ˢ X).image (fun z => z.1+z.2) := by
  obtain ⟨U,hu,hc,he⟩ := h
  have hs : X ⊆ ends n U := subset_union_left.trans_eq he
  obtain ⟨i,hi,j,hj,hij,hf⟩ := exists_ne_map_eq_of_card_image_lt
    (show (X.image (low n)).card < X.card from ht.trans_eq hx.symm)
  refine mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,?_⟩
  have := (mate hu (hs hi)).1
  have := (mate hu (hs hj)).1
  change i+j=n
  unfold low at hf; omega

lemma Sweep.decomp {k : ℕ} (h : Sweep n X Y) (hx : X.card = k) (hd : Disjoint X Y) :
    added n X Y ∈ powersetCard (4-(orbits n X).card) (slots n) ∧
    (fixed n X).card = 2*(orbits n X).card-k ∧
    Disjoint (fixed n X) (ends n (added n X Y)) ∧
    Y = fixed n X ∪ ends n (added n X Y) := by
  obtain ⟨U,hu,hc,he⟩ := h
  have hs : X ⊆ ends n U := subset_union_left.trans_eq he
  have ho := orbits_le hu hs
  have hf := covered hu hs
  have hw := ends_disjoint (ho.trans hu) (sdiff_subset.trans hu) disjoint_sdiff
  rw [added,he,orbits_full hu]
  refine ⟨mem_powersetCard.mpr ⟨sdiff_subset.trans hu,by rw [card_sdiff_of_subset ho,hc]⟩,
    ?_,Disjoint.mono_left sdiff_subset hw,?_⟩
  · rw [fixed,card_sdiff_of_subset hf,ends_card (ho.trans hu),hx]
  · have hh : X ∪ Y = ends n (orbits n X) ∪ ends n (U \ orbits n X) := by
      rw [← ends_union,union_sdiff_of_subset ho,he]
    rw [← union_sdiff_cancel_left hd,hh,union_sdiff_distrib,
      sdiff_eq_self_of_disjoint (Disjoint.mono_left hf hw).symm]
    rfl

lemma Sweep.reflected (h : Sweep n X Y) (hx : X.card = 4) (hy : Y.card = 4)
    (ht : (orbits n X).card = 4) : Y = X.image (n - ·) := by
  obtain ⟨U,hu,hc,he⟩ := h
  have hs : X ⊆ ends n U := subset_union_left.trans_eq he
  have ho := (card_image_iff.mp (ht.trans hx.symm) : Set.InjOn (low n) (↑X : Set ℕ))
  symm
  apply eq_of_subset_of_card_le
  · apply image_subset_iff.mpr
    intro i hi
    have hh := mate hu (hs hi)
    have hm := hh.2.2
    rw [← he] at hm
    refine (mem_union.mp hm).resolve_left fun hj => ?_
    have heq : i = n-i := ho hi hj (by rw [low,low,Nat.sub_sub_self hh.1,min_comm])
    obtain hi'|hi' := mem_union.mp (hs hi)
    · have := (slot _ _).mp (hu hi'); omega
    · obtain ⟨j,hj,hij⟩ := mem_image.mp hi'
      have := (slot _ _).mp (hu hj)
      change n-j=i at hij
      omega
  · have hi : Set.InjOn (n - ·) (↑X : Set ℕ) := by
      intro i hi j hj hij
      have := (mate hu (hs hi)).1
      have := (mate hu (hs hj)).1
      change n-i=n-j at hij
      omega
    rw [card_image_of_injOn hi,hx,hy]

end Erdos749.Moment.Octa
