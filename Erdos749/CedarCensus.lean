import Erdos749.CedarTrain

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {c : Config} {S T : Shell c} {l u v : Leaf} {p q : Rod} {U V : Bars}
  {a b d e f g h i j k m n r s t w x y z R H L N M : ℕ}

/-! Long live lists force the common clock close to an odd tick.
Two such ticks at nearby levels must coincide. -/

namespace Plan

variable (P : Plan c)

def hot (S : Shell c) := S.leaves.filter fun l => P.B < (P.plot S l).length

def rooms := (c.D+3)/P.Q + 1

def leaves := c.leaves*P.B + P.rooms*P.live

lemma budget (hl : l ∈ S.leaves) : (P.plot S l).length ≤ P.live := by
  rcases (leaf_min hl).eq_or_lt with he|he
  · rw [P.ground he.ge,List.length_singleton]
    exact Code.space_pos ..
  obtain ⟨s,hs,hf,-⟩ := branch hl he
  obtain ⟨h1,h2⟩ := fuse_count hf
  rw [P.fuse hf hs,train,scale_length]
  exact (P.code.stages (by omega) (h2.trans_eq P.pow)).many _

lemma slot (hl : l ∈ P.hot S) :
    ∃ j < c.D+3, Fuse c (S.b*c.H^j) l ∧ tick (S.b*c.H^j) l ≤ 2*S.n ∧
      (2*S.n-tick (S.b*c.H^j) l)*c.H^P.Q < S.b*c.H^j := by
  obtain ⟨hl,hh⟩ := mem_filter.mp hl
  have he : S.b < l.b := lt_of_not_ge (fun hb => by
    rw [P.ground hb,List.length_singleton] at hh
    exact hh.not_ge P.bp)
  obtain ⟨s,hs,hf,ht⟩ := branch hl he
  have hv : s ∈ S.levels := Shell.in_levels hf.power hs (by unfold tick at ht; omega)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  refine ⟨j,mem_range.mp hj,hf,ht,P.phase_short hf.power.pos ?_⟩
  by_contra! h
  obtain ⟨h1,h2⟩ := fuse_count hf
  rw [P.fuse hf hs,train,scale_length] at hh
  rw [(P.code.stages (by omega) (h2.trans_eq P.pow)).stop _ h] at hh
  exact hh.not_ge (P.code.spell _ (h2.trans_eq P.pow)).many

lemma hit (hf : Fuse c s l) (hg : Fuse c t u)
    (ht : tick s l ≤ n) (hu : tick t u ≤ n)
    (hs' : (n-tick s l)*c.H^P.Q < s) (ht' : (n-tick t u)*c.H^P.Q < t)
    (h : s ≤ t) (h' : t ≤ s*c.H^P.Q) : l = u := by
  have hp := pow_pos c.hp P.Q
  have h1 : n-tick s l < s :=
    (Nat.le_mul_of_pos_right _ hp).trans_lt hs'
  have h2 : n-tick t u < s := Nat.lt_of_mul_lt_mul_right (ht'.trans_le h')
  have hd := (hf.power.div hg.power h).trans hg.mark
  apply hf.unique hg
  by_contra hn
  rcases lt_or_gt_of_ne hn with he|he
  · have := Orchard.gap hf.mark hd he; omega
  · have := Orchard.gap hd hf.mark he; omega

lemma bucket (he : i / P.Q = j / P.Q) (hij : i ≤ j) :
    S.b*c.H^i ≤ S.b*c.H^j ∧ S.b*c.H^j ≤ S.b*c.H^i*c.H^P.Q := by
  have hj : j ≤ i+P.Q := by
    have := Nat.mod_lt j P.qp
    have hh := Nat.div_add_mod j P.Q
    rw [← he] at hh
    have := Nat.mul_div_le i P.Q
    omega
  rw [mul_assoc,← pow_add]
  exact ⟨Nat.mul_le_mul_left _ (Nat.pow_le_pow_right c.hp hij),
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right c.hp hj)⟩

theorem packed (S : Shell c) : (P.hot S).card ≤ P.rooms := by
  choose! f hf using fun l hl => P.slot (S:=S) (l:=l) hl
  apply le_trans _ (card_range P.rooms).le
  apply card_le_card_of_injOn (fun l => f l/P.Q)
  · intro l hl
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hf l hl).1.le))
  · intro l hl u hu he
    obtain ⟨-,h1,hl',hl''⟩ := hf l hl
    obtain ⟨-,h2,hu',hu''⟩ := hf u hu
    rcases le_total (f l) (f u) with hij|hij
    · obtain ⟨ha,hb⟩ := P.bucket (S:=S) he hij
      exact P.hit h1 h2 hl' hu' hl'' hu'' ha hb
    · obtain ⟨ha,hb⟩ := P.bucket (S:=S) he.symm hij
      exact (P.hit h2 h1 hu' hl' hu'' hl'' ha hb).symm

theorem census (S : Shell c) :
    ∑ l ∈ S.leaves, (P.plot S l).length ≤ P.leaves := by
  have he (l) (hl : l ∈ S.leaves) :
      (P.plot S l).length ≤ P.B + if P.B < (P.plot S l).length then P.live else 0 := by
    split
    · have := P.budget hl; omega
    · omega
  have hh := sum_le_sum he
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hh
  exact hh.trans (Nat.add_le_add (Nat.mul_le_mul_right _ S.census)
    (Nat.mul_le_mul_right _ (P.packed S)))

end Plan

end Erdos749.Cedar
