import Erdos749.SoundNeighbor

/-! Block lags, measured after the first new place. A lag of zero
corresponds exactly to the single adjacent predecessor. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Polynomial
variable {e h p q t u v w a b : ℕ}
variable {B C D : Base e}
variable {W : High} {R i j l : ℕ} {S : WordSet (Tags e)}
variable {V V' : Key e R} {A : Finset (ZMod R)} {σ τ : ℕ → ZMod R}
    {x y z c n k m u' w' : ℕ}

namespace Key


def lag (V V' : Key e R) := V'.B.height - V.C.height
def jump (V V' : Key e R) := V'.B.n / V.B.n

structure Path (V V' : Key e R) : Prop where
  low : Below V.C V'.B
  grow : V.C.height ≤ V'.B.height
  dist : V.lag V'=0 ∨ 2^(505*e) ≤ V.lag V'
  tie : V.lag V'=0 → V.C=V'.B
  deep : 2^(V.h+V.lag V') ≤ 2*V.jump V'
  small : V'.C.n ≤ tierMax e

lemma Path.divides (g : V.Path V') : V.B.n ∣ V'.B.n :=
  V.step.low.dvd.trans g.low.dvd

lemma Path.multiply (g : V.Path V') : V.B.n * V.jump V' = V'.B.n :=
  Nat.mul_div_cancel' g.divides

lemma Path.positive (g : V.Path V') : 0 < V.jump V' := by
  have hh := V'.B.pos
  rw [← g.multiply] at hh
  exact Nat.pos_of_mul_pos_left hh

lemma Path.first (g : V.Path V') : V.s ≤ V.jump V' := by
  apply Nat.le_of_mul_le_mul_left _ V.B.pos
  rw [← V.step.next,g.multiply]
  exact Nat.le_of_dvd V'.B.pos g.low.dvd

lemma Path.degree (g : V.Path V') : V'.B.height = V.B.height + (V.h+V.lag V') := by
  rw [← add_assoc,← show V.C.height = V.B.height + V.h from V.step.height,
    lag,Nat.add_sub_of_le g.grow]

lemma Path.correct (g : V.Path V') : 2*V.depthGap V'.B ≤ V.h+V.lag V' := by
  rw [depthGap,Base.depth,Base.depth,g.degree]
  omega

lemma wide_delay (he : 2048 ≤ e) : 16*amp e ≤ 2^(505*e) :=
  Power.mul (show 16 ≤ 2^4 by decide) le_rfl (by omega)

def oldRows (V V' : Key e R) :=
  Ico (amp e) (V.h + if V.lag V'=0 then 0 else amp e)

def levels (V : Key e R) := Ico (amp e) (V.h+amp e)

def stage (V : Key e R) (A : Finset (ZMod R)) (σ : ℕ → ZMod R)
    (S : WordSet (Tags e)) (v : ℕ) :=
  V.shell A σ S (min v V.h) (v-V.h)

def older (V V' : Key e R) (A : Finset (ZMod R)) (σ : ℕ → ZMod R) (S : WordSet (Tags e)) :=
  (V.oldRows V').biUnion (V.stage A σ S)

lemma slot (hv : v ∈ V.levels) : V.Slot (min v V.h) (v-V.h) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hv
  have hh := V.delay
  have hp : 0 < amp e := Nat.two_pow_pos _
  exact ⟨by omega,by omega,by omega,by intro; omega⟩

lemma old_level (hv : v ∈ V.oldRows V') : v ∈ V.levels := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hv
  exact mem_Ico.mpr ⟨hl,by split at hu <;> omega⟩

lemma old_short (g : V.Path V') (hv : v ∈ V.oldRows V') : 16*(v-V.h) ≤ V.lag V' := by
  obtain ⟨_,hu⟩ := mem_Ico.mp hv
  have hh := wide_delay V.start
  split at hu
  · omega
  · rcases g.dist with h|h <;> omega

lemma old_fit (g : V.Path V') (hv : v ∈ V.oldRows V') :
    span V.h (min v V.h) * 2^(v-V.h) ≤ V.jump V' := by
  by_cases hh : v < V.h
  · rw [min_eq_left hh.le,span_partial hh,Nat.sub_eq_zero_of_le hh.le,pow_zero,mul_one]
    apply le_trans _ g.first
    have := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hh
    change 2^v ≤ 2^V.h-1
    omega
  rw [min_eq_right (by omega),show span V.h V.h = V.s from span_full _]
  have hw := old_short g hv
  by_cases hu : v=V.h
  · rw [hu,Nat.sub_self,pow_zero,mul_one]
    exact g.first
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  exact (Power.mul (le_refl (2^1)) (Power.mul (Nat.sub_le (2^V.h) 1) le_rfl le_rfl)
    (by omega : 1+(V.h+(v-V.h)) ≤ V.h+V.lag V')).trans g.deep

end Key

lemma Guard.path {G : Arc e} (g : Guard G R) (hi : i < G.N) (hj : j < G.N)
    (hij : i < j) : (g.key hi).Path (g.key hj) := by
  have hc := G.climb (i:=i+1) hij hj.le
  have hu := G.mono (i:=i+1) hij hj.le
  have he : (g.key hi).lag (g.key hj) = (G.B j).height - (G.B (i+1)).height := rfl
  have hh : i+1=j ∨ 2^(505*e) ≤ (g.key hi).lag (g.key hj) := by
    rw [he]
    by_cases h : i+1=j
    · exact Or.inl h
    · right
      have := Nat.le_mul_of_pos_left (2^(505*e)) (show 0 < j-(i+1) by omega)
      omega
  refine ⟨G.below hij hj.le,hu,?_,?_,?_,G.upper hj⟩
  · rcases hh with rfl|h
    · exact Or.inl (Nat.sub_self _)
    · exact Or.inr h
  · intro hn
    rcases hh with rfl|h
    · rfl
    · have := Nat.two_pow_pos (505*e); omega
  · have hq : (g.key hi).h + (g.key hi).lag (g.key hj) = G.rise i j := by
      rw [he,Arc.rise]
      change (G.W i).h + _ = _
      have := (G.step i hi).height
      omega
    rw [hq]
    exact G.size hij.le hj.le

end Erdos749.Sound
