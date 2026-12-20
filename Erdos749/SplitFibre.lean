import Erdos749.SplitSurvivors

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Split

/-! At unequal lengths, delete a joint vertex only when the primary
product is unresolved. At equal lengths simply count the four orders. -/

open Shear (Table Y)
attribute [local irreducible] Plan.erase
variable {k l n : ℕ} {w : Table} {u v z : Link}

lemma erased {V : Type} {P : Plan V} {u v z : V × V}
    (hl : start ≤ l) (hkl : l ≤ k) (ha : P.live k l)
    (hu : u ∈ P.links k l) (hv : v ∈ P.near k l u) (hz : z ∈ P.near k l u)
    (hd : Plan.separate (u,v,z))
    (h₁ : ∀ i ∈ Ico l k, Y (w i) (P.word k u.1) = Y (w i) (P.word k v.1))
    (h₂ : ∀ i ∈ Ico l k, Y (w i) (P.word k u.1) = Y (w i) (P.word k z.1)) :
    u.1 ∈ P.erase w k := by
  have ht := Plan.tests_iff.mpr ⟨hu,hv,hz,ha,hd⟩
  have he : (u,v,z) ∈ P.marked w k l := mem_filter.mpr
    ⟨ht,fun i hi => mem_filter.mpr ⟨mem_univ _,h₁ i hi,h₂ i hi⟩⟩
  rw [Plan.erase,mem_biUnion]
  exact ⟨l,mem_Icc.mpr ⟨hl,hkl⟩,mem_image.mpr ⟨_,he,rfl⟩⟩

lemma one_left (hl : start ≤ l) (hkl : l < k) (ha : ¬Active first e k l)
    (hu : u ∈ fibre w k l n) (hv : v ∈ fibre w k l n) : left v = left u := by
  have hk := hl.trans hkl.le
  exact primary.single hl hkl (columns hk hl (belongs hu)).1
    (close_cols hk hl hkl.le (mates hkl.le hu hv)).1 ha

lemma secondary_row (hu : u ∈ fibre w k l n) (hv : v ∈ fibre w k l n) (hh : left v = left u)
    (i) (hi : i ∈ Ico l k) : Y (w i) (subword k (right u).1) =
      Y (w i) (subword k (right v).1) := by
  exact cancel (u := u.1) (v := v.1) (w i) (mem_Ico.mp hi).2
    (Prod.mk.inj hh.symm).1 (Shear.high_Y (same hu hv) i hi)

lemma right_ne (hl : start ≤ l) (hkl : l < k) (ha : ¬Active first e k l)
    (hu : u ∈ fibre w k l n) (hv : v ∈ fibre w k l n) (h : u ≠ v) :
    (right u).2 ≠ (right v).2 :=
  fun he => diff_small (hl.trans hkl.le) hu hv h
    (Prod.ext (congrArg Prod.snd (one_left hl hkl ha hu hv).symm) he)

theorem unequal (hl : start ≤ l) (hkl : l < k) : (fibre w k l n).card ≤ 2 := by
  by_contra! h
  obtain ⟨u,v,z,hu,hv,hz,huv,huz,hvz⟩ := two_lt_card_iff.mp h
  have hk := hl.trans hkl.le
  have hh := (mem_product.mp (mem_filter.mp hu).1).1
  have hx := mates hkl.le hu hv
  have hy := mates hkl.le hu hz
  by_cases ha : Active first e k l
  · apply no_outer hh
    exact erased hl hkl.le ha (belongs hu) hx hy
      ⟨diff_small hk hu hv huv,diff_small hk hu hz huz,diff_small hk hv hz hvz⟩
      (Shear.high_Y (same hu hv)) (Shear.high_Y (same hu hz))
  have hd : Plan.separate (right u,right v,right z) :=
    ⟨right_ne hl hkl ha hu hv huv,right_ne hl hkl ha hu hz huz,right_ne hl hkl ha hv hz hvz⟩
  have hc := columns hk hl (belongs hu)
  have he := close_cols hk hl hkl.le hx
  have hf := close_cols hk hl hkl.le hy
  by_cases hb : Active second r k l
  · apply no_inner hk hh
    exact erased hl hkl.le hb hc.2.2 he.2.2 hf.2.2 hd
      (secondary_row hu hv (one_left hl hkl ha hu hv))
      (secondary_row hu hz (one_left hl hkl ha hu hz))
  exact hd.1 (congrArg Prod.snd (aux.single hl hkl hc.2.1 he.2.1 hb).symm)

theorem equal (hk : start ≤ k) : (fibre w k k n).card ≤ 4 := by
  rcases (fibre w k k n).eq_empty_or_nonempty with h|⟨u,hu⟩
  · simp [h]
  let T (a : Pair) : Finset Pair := {a,a.swap}
  have ht (a) : (T a).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have hs : (fibre w k k n).card ≤ (T (left u) ×ˢ T (right u)).card := by
    apply card_le_card_of_injOn split _ involution.injective.injOn
    intro v hv
    have hc := columns hk hk (belongs hu)
    have he := close_cols hk hk le_rfl (mates le_rfl hu hv)
    apply mem_product.mpr
    exact ⟨by simpa only [T,split,mem_insert,mem_singleton] using
        primary.fixed hk hk hc.1 he.1 (primary.inactive first_tuned hk),
      by simpa only [T,split,mem_insert,mem_singleton] using
        aux.fixed hk hk hc.2.1 he.2.1 (aux.inactive second_tuned hk)⟩
  rw [card_product] at hs
  exact hs.trans (Nat.mul_le_mul (ht _) (ht _))

end Erdos749.Split
