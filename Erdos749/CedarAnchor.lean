import Erdos749.CedarCompare

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {c : Config} {S T : Shell c} {l u v : Leaf} {p q : Rod} {U V : Bars}
  {a b d e f g h i j k m n r s t w x y z R H L N M : ℕ}

/-! A deeper cut than the last fresh upper guard, so that all zippers
in the fixed prefix move by at most one step. -/

namespace Plan

variable (P : Plan c)

def stride := c.H^(P.Q+15)
def pivot (T : Shell c) (s : ℕ) := T.key (P.stride*s)
def start (T : Shell c) (s : ℕ) := T.n - 8*(P.stride*s)
def edge (T : Shell c) (s : ℕ) := P.start T (P.stride*s)
def fine (T : Shell c) (s : ℕ) := T.active.filter fun j => j ≤ P.stride*s

lemma stride_big : 8*c.H*P.speed ≤ P.stride := by
  have hh : 8*c.H ≤ c.H^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by have := c.high;omega)
  rw [stride,show P.Q+15 = 2+(P.Q+13) by omega,pow_add]
  exact Nat.mul_le_mul_right _ hh

lemma stride_high : c.H ≤ P.stride := (Nat.le_self_pow (by omega) _)
lemma stride_pos : 0 < P.stride := c.hp.trans_le P.stride_high
lemma power (hs : c.tower s) : c.tower (P.stride*s) := by
  obtain ⟨i,rfl⟩ := hs
  exact ⟨P.Q+15+i,(pow_add ..).symm⟩

lemma taller (s : ℕ) : c.H*s ≤ P.stride*s := Nat.mul_le_mul_right _ P.stride_high

lemma timing (h : Far T S s) : (2*S.n-2*T.n)*P.speed ≤ P.stride*s := by
  calc
    _ ≤ (8*c.H*s)*P.speed := Nat.mul_le_mul_right _
      (by have := h.close; rw [mul_assoc]; omega)
    _ = (8*c.H*P.speed)*s := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ P.stride_big

theorem bridge (h : Far T S s) : Bridge P T S (P.stride*s) (P.pivot T s) := by
  have hd := P.power h.power
  have hn := h.close
  have ht := P.taller s
  have he : T.n < P.pivot T s + 4*(P.stride*s) := T.key_low hd.pos
  have ha : P.pivot T s = 0 ∨ P.pivot T s+P.stride*s ≤ T.n := by
    rcases Nat.eq_zero_or_pos (P.pivot T s) with h0|h0
    · exact .inl h0
    · have h1 : P.pivot T s + 3*(P.stride*s) ≤ T.n := Shell.key_high h0
      omega
  exact ⟨⟨h.lt.le,by omega,hd,h.base.trans (h.power.next.le.trans ht),T.key_le _,T.key_div _,
    .inr ha,by omega⟩,P.timing h,ha⟩

lemma before_band (_h : Far T S s) {U : Shell c} (hle : T.n ≤ U.n)
    (hj : j ∈ U.active) (hi : i ∈ U.band j) (ha : i < P.pivot T s) :
    P.stride*s ≤ j := by
  have hh : P.pivot T s + 3*(P.stride*s) ≤ T.n := Shell.key_high (show 0 < P.pivot T s by omega)
  have := Shell.band_near hi (Shell.active_info hj).1.pos
  omega

lemma after_band (h : Far T S s) {U : Shell c} (hle : T.n ≤ U.n)
    (hj : j ∈ P.fine U s) (hi : i ∈ U.band j) : P.pivot T s ≤ i := by
  by_contra! hh
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  have he := le_antisymm hj' (P.before_band h hle hj hi hh)
  subst j
  have hx := Shell.key_mono hle (P.stride*s)
  have := (Shell.band_iff.mp hi).1
  unfold pivot at hh; omega

lemma coarse (h : Far T S s) {U : Shell c} (hle : U.n ≤ S.n)
    (hj : j ∈ U.active) (hj' : j ∉ P.fine U s) : U.key j ≤ P.pivot T s := by
  have h1 : P.stride*s < j := lt_of_not_ge (fun hh => hj' (mem_filter.mpr ⟨hj,hh⟩))
  obtain ⟨ht,-,hp⟩ := Shell.active_info hj
  have h2 := (Nat.mul_le_mul_right _ c.high).trans ((P.power h.power).jump ht h1)
  have h3 := (P.bridge h).endgame
  have h4 := Shell.key_high hp
  omega

lemma edge_low (h : Far T S s) : P.edge T s ≤ P.pivot T s := by
  have h1 := (P.bridge h).endgame
  have h2 := Nat.le_mul_of_pos_left (P.stride*s) P.stride_pos
  have := h.lt
  unfold edge start; omega

lemma edge_left {U : Shell c} (hle : T.n ≤ U.n) (hj : j ∈ P.fine U s) :
    P.edge T s ≤ P.start U j := by
  have hh := Nat.mul_le_mul_left P.stride (mem_filter.mp hj).2
  unfold edge start; omega

lemma window (h : Far T S s) : P.start S s ≤ P.pivot T s :=
  Nat.sub_le_iff_le_add.mpr (P.bridge h).endgame

lemma edge_span (h : Far T S s) : S.n - P.edge T s ≤ 16*P.stride*P.stride*s := by
  have hh := h.close
  have ht := (P.taller s).trans (Nat.le_mul_of_pos_left (P.stride*s) P.stride_pos)
  unfold edge start
  rw [mul_assoc 16, mul_assoc 16, mul_assoc P.stride]
  omega

lemma joint_band {U : Shell c} (hle : T.n ≤ U.n) (hj : j ∈ U.active) (hl : l ∈ T.leaves)
    (hi : l.Hit i) (hx : i ∈ U.band j) (hk : l.Hit k) : k ∈ U.band j := by
  obtain ⟨hd,hb,-⟩ := Shell.active_info hj
  have hb' := (Shell.mono hle).trans hb
  have hn := U.key_low hd.pos
  obtain ⟨ha,he⟩ := Shell.band_iff.mp hx
  have h1 := (cut_at (S:=T) hd hb' (dvd_add (U.key_div j) dvd_rfl)
    (show T.n ≤ U.key j+j+8*j by omega)).after hl hi ha
  have h2 := cut_at (S:=T) hd hb' (dvd_add (U.key_div j) (dvd_mul_left j 2))
    (show T.n ≤ U.key j+2*j+8*j by omega) _ hl (hi.1.trans_lt he)
  exact Shell.band_iff.mpr ⟨h1.trans hk.1,hk.2.trans_le h2⟩

end Plan

end Erdos749.Cedar
