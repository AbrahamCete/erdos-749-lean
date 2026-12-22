import Erdos749.CedarPlan

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {c : Config} {S T : Shell c} {l u v : Leaf} {p q : Rod} {U V : Bars}
  {a b d e f g h i j k m n r s t w x y z R H L N M : ℕ}

/-! Each physical transition sits at an odd multiple of its own
dyadic unit. Across the entire common prefix at most one fires. -/

namespace Plan

variable (P : Plan c)

def bell (s : ℕ) (l : Leaf) (i : ℕ) := tick s l * P.speed + (2*i+1)*s

def Event (T S : Shell c) (l : Leaf) :=
  ∃ s i, Fuse c s l ∧ i < P.steps ∧ (2*S.n-2*T.n)*P.speed ≤ s ∧
    2*T.n*P.speed < P.bell s l i ∧ P.bell s l i ≤ 2*S.n*P.speed

lemma phase_iff (hs : 0 < s) :
    i < P.phase S s l ↔ P.bell s l i ≤ 2*S.n*P.speed := by
  rw [Nat.lt_iff_add_one_le,phase,Nat.le_div_iff_mul_le (by omega : 0 < 2*s)]
  unfold bell
  rw [Nat.sub_mul,show (i+1)*(2*s) = (2*i+1)*s+s by ring]
  have := Nat.le_mul_of_pos_left s (by omega : 0 < 2*i+1)
  omega

lemma bell_mark (hf : Fuse c s l) (i : ℕ) : s ∣ P.bell s l i :=
  dvd_add (dvd_mul_of_dvd_left hf.mark _) (dvd_mul_left _ _)

lemma bell_separate (hf : Fuse c s l) (hg : Fuse c t u) (hs : s < t) (i j : ℕ) :
    P.bell s l i ≠ P.bell t u j := by
  intro he
  have hm : 2*s ∣ P.bell s l i := he.symm ▸
    (hf.power.dyad.double.dvd hg.power.dyad (hf.power.dyad.twice hg.power.dyad hs)).trans
      (P.bell_mark hg j)
  have he' : 2*s ∣ tick s l * P.speed := by rw [mul_comm]; exact mul_dvd_mul hf.mark P.even
  have hh : 2*s ∣ (2*i+1)*s := (Nat.dvd_add_iff_right he').mpr hm
  have := Nat.dvd_of_mul_dvd_mul_right hf.power.pos hh
  omega

lemma offset (hs : 0 < s) (hi : i < P.steps) : (2*i+1)*s < s*P.speed := by
  rw [mul_comm]
  exact Nat.mul_lt_mul_of_pos_left (by have := P.fast; omega) hs

lemma bell_unique (hf : Fuse c s l) (hg : Fuse c t u) (hi : i < P.steps) (hj : j < P.steps)
    (he : P.bell s l i = P.bell t u j) : l = u := by
  have hst := le_antisymm (le_of_not_gt (fun h => P.bell_separate hg hf h j i he.symm))
    (le_of_not_gt (fun h => P.bell_separate hf hg h i j he))
  subst t
  apply hf.unique hg
  have := P.offset hf.power.pos hi
  have := P.offset hf.power.pos hj
  unfold bell at he
  by_contra hn
  rcases lt_or_gt_of_ne hn with hh|hh
  · have hw := Nat.mul_le_mul_right P.speed (Orchard.gap hf.mark hg.mark hh)
    rw [add_mul] at hw; omega
  · have hw := Nat.mul_le_mul_right P.speed (Orchard.gap hg.mark hf.mark hh)
    rw [add_mul] at hw; omega

lemma event_unique (he : P.Event T S l) (he' : P.Event T S u) : l = u := by
  obtain ⟨s,i,hf,hi,hs,hl,hr⟩ := he
  obtain ⟨t,j,hg,hj,ht,hl',hr'⟩ := he'
  apply P.bell_unique hf hg hi hj
  rw [Nat.sub_mul] at hs ht
  have hd : min s t ∣ s ∧ min s t ∣ t := by
    rcases le_total s t with h|h
    · rw [min_eq_left h]; exact ⟨dvd_refl _,hf.power.div hg.power h⟩
    · rw [min_eq_right h]; exact ⟨hg.power.div hf.power h,dvd_refl _⟩
  have hm := hd.1.trans (P.bell_mark hf i)
  have hm' := hd.2.trans (P.bell_mark hg j)
  by_contra hn
  rcases lt_or_gt_of_ne hn with hh|hh
  · have := Orchard.gap hm hm' hh; omega
  · have := Orchard.gap hm' hm hh; omega

end Plan

end Erdos749.Cedar
